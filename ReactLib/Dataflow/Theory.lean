/-
Theories: sorts, operations, and the boundary of each operation.
-/
import Dataflow.Types

namespace Dataflow

universe u v

/-- A theory over sorts `S` with operations `Op`: each operation has a domain and a codomain,
monomials of sorts. An operation `o` is a box with one input wire of each sort of `dom o`, in
order, and one output wire of each sort of `cod o`. -/
structure Theory (S : Type) (Op : Type u) where
  /-- The sorts of the inputs of an operation, in order. -/
  dom : Op → Mono S
  /-- The sorts of the outputs of an operation, in order. -/
  cod : Op → Mono S

namespace Theory

variable {S S' : Type} {Op : Type u} {Op' : Type v}

/-- A morphism of theories: a map of sorts and a map of operations that preserves boundaries,
such as the embedding of one theory into a larger one. -/
structure Hom (T : Theory S Op) (T' : Theory S' Op') where
  /-- The image of each sort. -/
  sort : S → S'
  /-- The image of each operation. -/
  op : Op → Op'
  dom_op : ∀ o, T'.dom (op o) = (T.dom o).map sort
  cod_op : ∀ o, T'.cod (op o) = (T.cod o).map sort

/-- The sum of two theories over the same sorts: the operations of either. -/
def sum {O₁ O₂ : Type u} (T₁ : Theory S O₁) (T₂ : Theory S O₂) : Theory S (O₁ ⊕ O₂) where
  dom := Sum.elim T₁.dom T₂.dom
  cod := Sum.elim T₁.cod T₂.cod

end Theory

end Dataflow
