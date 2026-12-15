/-!
Translation validation for sequential, effect-free 64-bit copies and
constant materializations. Registers and programs have no size bound.
The caller supplies the externally dead destinations from the use census.
-/
namespace CopyKernel

abbrev State := Nat → BitVec 64

inductive Source where
  | input (register : Nat)
  | literal (word : BitVec 64)
  deriving DecidableEq

structure Write where
  destination : Nat
  source : Source

abbrev Program := List Write

def read (state : State) : Source → BitVec 64
  | .input register => state register
  | .literal word => word

def step (state : State) (row : Write) : State :=
  fun register => if register = row.destination then read state row.source else state register

def execute (state : State) : Program → State
  | [] => state
  | row :: rest => execute (step state row) rest

-- Substitute backwards. Each read observes the previous version, even
-- when a later write reuses the source register.
def substitute (row : Write) : Source → Source
  | .input register => if register = row.destination then row.source else .input register
  | .literal word => .literal word

def resolve : Program → Nat → Source
  | [], register => .input register
  | row :: rest, register => substitute row (resolve rest register)

theorem resolve_correct (state : State) (program : Program) (register : Nat) :
    read state (resolve program register) = execute state program register := by
  induction program generalizing state with
  | nil => rfl
  | cons row rest inductionHypothesis =>
    rw [resolve, execute, ← inductionHypothesis]
    cases resolve rest register with
    | literal => rfl
    | input source =>
      by_cases same : source = row.destination <;> simp [substitute, read, step, same]

def writes (program : Program) := program.map Write.destination

theorem untouched (program : Program) (register : Nat)
    (absent : register ∉ writes program) : resolve program register = .input register := by
  induction program with
  | nil => rfl
  | cons row rest inductionHypothesis =>
    simp only [writes, List.map_cons, List.mem_cons, not_or] at absent
    rw [resolve, inductionHypothesis absent.2]
    simp [substitute, absent.1]

-- Only an original destination may be private. Check the union so a
-- replacement cannot silently corrupt an unrelated register.
def accepts (before after : Program) (dead : List Nat) : Bool :=
  dead.all (fun register => decide (register ∈ writes before)) &&
  (writes before ++ writes after).all (fun register =>
    decide (register ∈ dead) || decide (resolve before register = resolve after register))

def Preserves (before after : Program) (dead : List Nat) : Prop :=
  ∀ (state : State) (register : Nat), register ∉ dead →
    execute state before register = execute state after register

theorem sound (before after : Program) (dead : List Nat)
    (accepted : accepts before after dead = true) : Preserves before after dead := by
  intro state register visible
  rw [← resolve_correct, ← resolve_correct]
  by_cases touched : register ∈ writes before ++ writes after
  · have agreement := List.all_eq_true.mp (Bool.and_eq_true_iff.mp accepted).2 register touched
    simp [visible] at agreement
    rw [agreement]
  · simp only [List.mem_append, not_or] at touched
    rw [untouched before register touched.1, untouched after register touched.2]

-- A reaching constant can justify materializing an input. Never use it
-- to identify two distinct registers or to replace a literal by a read.
abbrev Facts := Nat → Option (BitVec 64)

def agrees (facts : Facts) (original replacement : Source) : Bool :=
  match original, replacement with
  | .input register, .literal word => decide (facts register = some word)
  | left, right => decide (left = right)

def checksWithFacts (facts : Facts) (before after : Program) (dead : List Nat) : Bool :=
  (writes before ++ writes after).all (fun register =>
    decide (register ∈ dead) || agrees facts (resolve before register) (resolve after register))

theorem preservesWithFacts (facts : Facts) (before after : Program) (dead : List Nat)
    (checked : checksWithFacts facts before after dead = true)
    (state : State) (valid : ∀ register word, facts register = some word → state register = word)
    (register : Nat) (visible : register ∉ dead) :
    execute state before register = execute state after register := by
  rw [← resolve_correct, ← resolve_correct]
  by_cases touched : register ∈ writes before ++ writes after
  · have agreement := List.all_eq_true.mp checked register touched
    simp only [visible, decide_false, Bool.false_or] at agreement
    cases original : resolve before register <;> cases replacement : resolve after register <;>
      simp_all [agrees, read]
  · simp only [List.mem_append, not_or] at touched
    rw [untouched before register touched.1, untouched after register touched.2]

-- Any continuation whose observations ignore the dead set may consume
-- the replacement. Results can include termination and proof predicates.
theorem contextual {Result : Type} (before after : Program) (dead : List Nat)
    (accepted : accepts before after dead = true)
    (observe : State → Result)
    (depends : ∀ left right, (∀ register, register ∉ dead → left register = right register) →
      observe left = observe right) (initial : State) :
    observe (execute initial before) = observe (execute initial after) :=
  depends _ _ (sound before after dead accepted initial)

-- Equality for every concrete register file distinguishes both input
-- identities and all 2^64 literal words.
theorem distinguish (left right : Source)
    (same : ∀ state, read state left = read state right) : left = right := by
  cases left with
  | literal first =>
    cases right with
    | literal second => exact congrArg Source.literal (same (fun _ => 0))
    | input register =>
      have zero : first = 0 := same (fun _ => 0)
      have one : first = 1 := same (fun _ => 1)
      exact absurd (zero.symm.trans one) (by decide)
  | input first =>
    cases right with
    | literal word =>
      have zero : 0 = word := same (fun _ => 0)
      have one : 1 = word := same (fun _ => 1)
      exact absurd (zero.trans one.symm) (by decide)
    | input second =>
      by_cases equal : first = second
      · exact congrArg Source.input equal
      · have conflict := same (fun index => if index = second then 1 else 0)
        simp [read, equal] at conflict

theorem exact_decision (before after : Program) (dead : List Nat)
    (privateOnly : ∀ register ∈ dead, register ∈ writes before) :
    accepts before after dead = true ↔ Preserves before after dead := by
  refine ⟨sound before after dead, ?_⟩
  intro equivalent
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr fun register member => decide_eq_true (privateOnly register member)
  · apply List.all_eq_true.mpr
    intro register _
    by_cases hidden : register ∈ dead
    · simp [hidden]
    · have same : resolve before register = resolve after register := by
        apply distinguish
        intro state
        rw [resolve_correct, resolve_correct]
        exact equivalent state register hidden
      simp [same]

-- Redirecting any live copy to a different input must fail, independently
-- of the register numbers, including aliasing with the destination.
theorem reject_redirect (first second destination : Nat) (different : first ≠ second) :
    accepts [⟨destination, .input first⟩] [⟨destination, .input second⟩] [] = false := by
  simp [accepts, writes, resolve, substitute, different]

-- A necessary destination changes for at least one initial state.
-- Every equivalent program has to write it, regardless of placement.
def essential (before : Program) (dead : List Nat) (register : Nat) : Bool :=
  decide (register ∉ dead) && decide (resolve before register ≠ .input register)

def minimal (before after : Program) (dead : List Nat) : Bool :=
  accepts before after dead && decide (writes after).Nodup &&
    (writes after).all (essential before dead)

def Optimal (before after : Program) (dead : List Nat) : Prop :=
  Preserves before after dead ∧
    ∀ other, Preserves before other dead → after.length ≤ other.length

theorem optimal (before after : Program) (dead : List Nat)
    (checked : minimal before after dead = true) : Optimal before after dead := by
  simp only [minimal, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    essential] at checked
  refine ⟨sound before after dead checked.1.1, ?_⟩
  intro other equivalent
  have subset : writes after ⊆ writes other := by
    intro register member
    obtain ⟨visible, changed⟩ := checked.2 register member
    apply Classical.byContradiction
    intro missing
    apply changed
    apply distinguish
    intro state
    rw [resolve_correct, equivalent state register visible, ← resolve_correct,
      untouched other register missing]
  simpa [writes] using checked.1.2.length_le_of_subset subset

-- Failure cases keep their original outputs live and change only the
-- proposed program. Use a full-width literal and an overwritten input.
example : accepts [⟨2,.literal 18446744073709551615⟩] [⟨2,.literal 0⟩] [] = false := by decide +kernel
example : accepts [⟨2,.input 0⟩,⟨0,.input 1⟩] [⟨0,.input 1⟩,⟨2,.input 0⟩] [] = false := by decide +kernel
example : accepts [⟨2,.input 0⟩] [⟨2,.input 0⟩,⟨3,.input 0⟩] [3] = false := by decide +kernel
example : minimal [⟨2,.input 0⟩] [⟨2,.input 0⟩,⟨2,.input 0⟩] [] = false := by decide +kernel

end CopyKernel
