/-
Examples: a small theory of arithmetic, a few of its string diagrams as open hypergraphs, and
tape diagrams over it.
-/
import Dataflow.Tape.Rig

namespace Dataflow.Examples

open CategoryTheory MonoidalCategory Limits OpenHypergraph

/-- The sorts: natural numbers and booleans. -/
inductive Ty
  | nat
  | bool
  deriving DecidableEq

/-- The operations: addition and comparison. -/
inductive Arith
  | add
  | lt

/-- `add : ℕ ⊗ ℕ → ℕ` and `lt : ℕ ⊗ ℕ → 𝔹`. -/
def arith : Theory Ty Arith where
  dom
    | .add => [.nat, .nat]
    | .lt => [.nat, .nat]
  cod
    | .add => [.nat]
    | .lt => [.bool]

/-- `x ↦ x + x`: a copy, then an addition. -/
def double : OpenHypergraph arith [.nat] [.nat] :=
  compose (copy Ty.nat) (box Arith.add)

/-- `(x, y) ↦ (x, y, y)`. -/
def idCopy : OpenHypergraph arith [.nat, .nat] [.nat, .nat, .nat] :=
  tensor (OpenHypergraph.id [Ty.nat]) (copy Ty.nat)

/-- `(x, y, z) ↦ (x + y, z)`. -/
def addId : OpenHypergraph arith [.nat, .nat, .nat] [.nat, .nat] :=
  tensor (box Arith.add) (OpenHypergraph.id [Ty.nat])

/-- `(x, y) ↦ x + y < y`: the second input is used twice. -/
def sumLt : OpenHypergraph arith [.nat, .nat] [.bool] :=
  compose idCopy (compose addId (box Arith.lt))

/-- Composing with the identity changes nothing, up to isomorphism. -/
example : compose (OpenHypergraph.id _) (box (T := arith) Arith.add) ≈ box Arith.add :=
  (idCompose _).equiv

/-- The same, in the category of open hypergraphs, where it is an equation. -/
example : 𝟙 _ ≫ Boundary.homOf (box (T := arith) Arith.add) = Boundary.homOf (box Arith.add) :=
  Category.id_comp _

/-- In `x ↦ x + x`, the addition reads one and the same vertex twice: the outputs of the copy are
glued to the inputs of the addition. -/
theorem double_reads_one_vertex_twice : ∀ e, ∃ v, double.graph.src e = [v, v] := by
  intro e
  induction e using Quot.ind with | mk e => ?_
  rcases e with e | e
  · exact e.elim
  · refine ⟨Quot.mk _ (.inl ()), ?_⟩
    have h0 : (Quot.mk _ (.inr (.inl ⟨0, by decide⟩)) : double.graph.V) = Quot.mk _ (.inl ()) :=
      Eq.symm (Quot.sound ⟨⟨0, by decide⟩, rfl, rfl⟩)
    have h1 : (Quot.mk _ (.inr (.inl ⟨1, by decide⟩)) : double.graph.V) = Quot.mk _ (.inl ()) :=
      Eq.symm (Quot.sound ⟨⟨1, by decide⟩, rfl, rfl⟩)
    show [(Quot.mk _ (.inr (.inl ⟨0, by decide⟩)) : double.graph.V),
      (Quot.mk _ (.inr (.inl ⟨1, by decide⟩)) : double.graph.V)] = _
    rw [h0, h1]
    rfl

/-! ### Monogamy and acyclicity -/

/-- A box is a plain string diagram. -/
example : (box (T := arith) Arith.add).Monogamous ∧ (box (T := arith) Arith.add).Acyclic :=
  ⟨monogamous_box _, acyclic_box _⟩

/-- Copying a number next to an addition is dataflow: left-monogamous and acyclic. -/
example : (tensor (copy (T := arith) Ty.nat) (box Arith.add)).LeftMonogamous ∧
    (tensor (copy (T := arith) Ty.nat) (box Arith.add)).Acyclic :=
  ⟨(leftMonogamous_copy _).tensor (monogamous_box _).1, (acyclic_copy _).tensor (acyclic_box _)⟩

/-- Copying is not right-monogamous: it reads its input twice. -/
example : ¬ (copy (T := arith) Ty.nat).RightMonogamous := not_rightMonogamous_copy _

/-- The predicates hold of morphisms of the category of open hypergraphs. -/
example : Boundary.IsLeftMonogamous (Boundary.homOf (discard (T := arith) Ty.bool)) :=
  (Boundary.isLeftMonogamous_homOf _).2 (leftMonogamous_discard _)

/-! ### Tape diagrams -/

/-- `(b, x) ↦ if b then x + x else x`: branch on `b`, double `x` on the first tape, leave it
alone on the second, and merge the two tapes. -/
def doubleIf : Tape.of (T := arith) (bool := Ty.bool) [[.bool, .nat]] ⟶ Tape.of [[.nat]] :=
  Tape.ite (Boundary.homOf double) (𝟙 _)

/-- As a morphism of tapes, it is right-monogamous and acyclic: composition preserves both. -/
example : Boundary.IsRightMonogamous doubleIf.hom ∧ Boundary.IsAcyclic doubleIf.hom :=
  doubleIf.property

/-- Up to the equations, tape diagrams form a rig category: the product distributes over the
sum, which is a coproduct. -/
example : IsMonoidalDistrib (TapeDiagram arith Ty.bool) := inferInstance

/-- Two independent conditionals commute: running `doubleIf` on the left monomial, then on the
right one, is running it on the right one, then on the left one. -/
example : TapeDiagram.mk doubleIf ▷ TapeDiagram.of [[.bool, .nat]] ≫
      TapeDiagram.of [[.nat]] ◁ TapeDiagram.mk doubleIf =
    TapeDiagram.of [[.bool, .nat]] ◁ TapeDiagram.mk doubleIf ≫
      TapeDiagram.mk doubleIf ▷ TapeDiagram.of [[.nat]] :=
  (MonoidalCategory.whisker_exchange _ _).symm

end Dataflow.Examples
