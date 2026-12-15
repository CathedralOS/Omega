/-!
Word results and ordered proof subjects of scalar arithmetic regions.
The initial file has the independently established live-in words installed.
The hidden set consists of private outputs and fresh temporaries.
-/
namespace WordKernel

abbrev Word := BitVec 64
abbrev State := Nat → Word

inductive Operand where
  | reg (index : Nat)
  | imm (word : Word)

def operandValue (state : State) : Operand → Word
  | .reg index => state index
  | .imm word => word

inductive Op where
  | move (source : Operand)
  | sign32 (source : Nat)
  | mask (source : Nat) (bits : Word)
  | band (left right : Nat)
  | xor (left right : Nat)
  | add (left : Nat) (right : Operand)
  | mul (left right : Nat)
  | exact (subtract : Bool) (evidence : List Nat) (left : Nat) (right : Operand)

structure Row where
  destination : Nat
  operation : Op

abbrev Program := List Row
abbrev Event := Bool × List Nat × Word × Word

def extend (word : Word) := (word.setWidth 32).signExtend 64

@[simp] theorem twice (word : Word) : extend (extend word) = extend word := by
  have low (value : BitVec 32) : (value.signExtend 64).setWidth 32 = value := by
    apply BitVec.eq_of_getLsbD_eq
    intro index bound
    simp [BitVec.getElem_signExtend, bound, show index < 64 by omega]
  simp [extend, low]

def eval (state : State) : Op → Word × List Event
  | .move source => (operandValue state source, [])
  | .sign32 source => (extend (state source), [])
  | .mask source bits => (state source &&& bits, [])
  | .band left right => (state left &&& state right, [])
  | .xor left right => (state left ^^^ state right, [])
  | .add left right => (state left + operandValue state right, [])
  | .mul left right => (state left * state right, [])
  | .exact subtract evidence left right =>
    let first := state left
    let second := operandValue state right
    (if subtract then first - second else first + second,
      [(subtract, evidence, first, second)])

def run (state : State) : Program → State × List Event
  | [] => (state, [])
  | row :: rest =>
    let result := eval state row.operation
    let next := run (fun index => if index = row.destination then result.1 else state index) rest
    (next.1, result.2 ++ next.2)

def written (program : Program) := program.map Row.destination

theorem frame (state : State) (program : Program) (index : Nat)
    (absent : index ∉ written program) : (run state program).1 index = state index := by
  induction program generalizing state with
  | nil => rfl
  | cons row rest inductionHypothesis =>
    simp only [written, List.map_cons, List.mem_cons, not_or] at absent
    simp only [run, inductionHypothesis _ absent.2, ite_eq_right absent.1]

def setup (state : State) : List (Nat × Word) → State
  | [] => state
  | (register, word) :: rest =>
    fun index => if index = register then word else setup state rest index

def Preserves (before after : Program) (hidden : List Nat) (inputs : List (Nat × Word)) :=
  ∀ state : State, let initial := setup state inputs
    (run initial before).2 = (run initial after).2 ∧
    ∀ index ∉ hidden, (run initial before).1 index = (run initial after).1 index

theorem sound (before after : Program) (hidden : List Nat) (inputs : List (Nat × Word))
    (proof : ∀ state : State, let initial := setup state inputs
       (run initial before).2 = (run initial after).2 ∧
       ∀ index ∈ written before ++ written after, index ∉ hidden →
          (run initial before).1 index = (run initial after).1 index) :
    Preserves before after hidden inputs := by
  intro state
  refine ⟨(proof state).1, ?_⟩
  intro index visible
  by_cases changed : index ∈ written before ++ written after
  · exact (proof state).2 index changed visible
  · simp only [List.mem_append, not_or] at changed
    rw [frame _ before index changed.1, frame _ after index changed.2]

-- Even if the result is dead, neither its proof subject nor its token
-- can disappear. Addition gives the same word when the inputs swap.
example : ¬ Preserves [⟨2, .exact false [1, 7] 0 (.reg 1)⟩]
    [⟨2, .exact false [1, 7] 1 (.reg 0)⟩] [2] [] := by
  intro preserves
  have subjects := (preserves (fun index => if index = 0 then 1 else 2)).1
  simp [run, eval, setup, operandValue] at subjects

example : ¬ Preserves [⟨2, .exact true [1, 7] 0 (.imm 1)⟩]
    [⟨2, .exact true [1, 8] 0 (.imm 1)⟩] [2] [] := by
  intro preserves
  have subjects := (preserves (fun _ => 0)).1
  simp [run, eval, setup, operandValue] at subjects

end WordKernel
