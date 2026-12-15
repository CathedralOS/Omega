/-!
Translation validation for sequential, effect-free 64-bit copies and
constant materializations. Registers and programs have no size bound.
The caller supplies the externally dead destinations from the use census.
-/
namespace CopyKernel

abbrev State := Nat → BitVec 64

inductive Source where
  | input (register : Nat)
  | literal (word : Nat)
  deriving DecidableEq

structure Write where
  destination : Nat
  source : Source

abbrev Program := List Write

def read (state : State) : Source → BitVec 64
  | .input register => state register
  | .literal word => BitVec.ofNat 64 word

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

-- Any continuation whose observations ignore the dead set may consume
-- the replacement. Results can include termination and proof predicates.
theorem contextual {Result : Type} (before after : Program) (dead : List Nat)
    (accepted : accepts before after dead = true)
    (observe : State → Result)
    (depends : ∀ left right, (∀ register, register ∉ dead → left register = right register) →
      observe left = observe right) (initial : State) :
    observe (execute initial before) = observe (execute initial after) :=
  depends _ _ (sound before after dead accepted initial)

end CopyKernel

