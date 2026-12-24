/-
Tape diagrams with Boolean branching, as open hypergraphs of open hypergraphs.

A tape diagram has two levels. The inner level is made of string diagrams over a theory `T`:
open hypergraphs, up to isomorphism, whose wires carry sorts and whose boxes carry operations of
`T`. The outer level, the tape itself, is an open hypergraph over the theory `tapeTheory T bool`:

* its vertices, the tapes, carry monomials of sorts: the product type that flows along a tape;
* its hyperedges are either string diagrams `a → b` of `T`, from one tape to one tape, or
  branches `X ⊗ bool ⊗ Y → X ⊗ Y + X ⊗ Y`, which send the data `X ⊗ Y` along one of two
  tapes, chosen by a Boolean of sort `bool`.

So the boundaries of a tape diagram are polynomials: lists of monomials, the sums of products.
Tapes may be merged and created (the commutative monoid of the outer level), but not copied or
discarded: there is no nondeterministic branching. This is right-monogamy of the outer open
hypergraph. With acyclicity, it is preserved by composition, so tape diagrams form a wide
subcategory of the category of open hypergraphs over `tapeTheory T bool`.
-/
import Mathlib.CategoryTheory.Widesubcategory
import Dataflow.OpenHypergraph.Monogamy

namespace Dataflow

open CategoryTheory

universe u

variable {S : Type} {Op : Type u}

/-- The operations of tapes over the theory `T`: branching on a Boolean, and string diagrams of
`T` up to isomorphism. -/
inductive TapeOp (T : Theory S Op) : Type (max 1 u)
  /-- Branching `X ⊗ bool ⊗ Y → X ⊗ Y + X ⊗ Y`: the data `X ⊗ Y` goes along the first tape if
  the Boolean is true, and along the second if it is false. The Boolean may sit anywhere in the
  monomial, so that branches stay branches when data is added on either side. -/
  | branch (X Y : Mono S)
  /-- A string diagram `a → b` of `T`, from a tape carrying `a` to a tape carrying `b`. -/
  | diagram {a b : Mono S} (f : Boundary.of (T := T) a ⟶ Boundary.of b)

namespace TapeOp

variable {T : Theory S Op}

/-- The tapes into an operation. -/
def dom (bool : S) : TapeOp T → Poly S
  | .branch X Y => [X ++ bool :: Y]
  | .diagram (a := a) _ => [a]

/-- The tapes out of an operation. -/
def cod : TapeOp T → Poly S
  | .branch X Y => [X ++ Y, X ++ Y]
  | .diagram (b := b) _ => [b]

end TapeOp

/-- The theory of the outer level of tape diagrams over `T`: sorts are monomials of `T`, and
operations are branches on the Boolean sort `bool` and string diagrams of `T`. -/
def tapeTheory (T : Theory S Op) (bool : S) : Theory (Mono S) (TapeOp T) where
  dom := TapeOp.dom bool
  cod := TapeOp.cod

/-- The category of tape diagrams over `T` with Boolean sort `bool`: its objects are polynomials,
and its morphisms the right-monogamous acyclic open hypergraphs over `tapeTheory T bool`, up to
isomorphism. -/
abbrev Tape (T : Theory S Op) (bool : S) : Type :=
  WideSubcategory (Boundary.rightMonogamousAcyclic (T := tapeTheory T bool))

namespace Tape

variable {T : Theory S Op} {bool : S}

open OpenHypergraph

/-- A polynomial, as an object of the category of tapes. -/
def of (A : Poly S) : Tape T bool := ⟨Boundary.of A⟩

/-- The tape diagram of a right-monogamous acyclic open hypergraph over `tapeTheory T bool`. -/
def homOf {A B : Poly S} (F : OpenHypergraph (tapeTheory T bool) A B) (h : F.RightMonogamous)
    (h' : F.Acyclic) : of (T := T) (bool := bool) A ⟶ of B :=
  ⟨Boundary.homOf F, h, h'⟩

/-- The symmetry of the sum `A + B → B + A`, which swaps the tapes of `A` with those of `B`. -/
def swap (A B : Poly S) : of (T := T) (bool := bool) (A ++ B) ⟶ of (B ++ A) :=
  homOf (OpenHypergraph.swap A B) (monogamous_swap A B).2 (acyclic_swap A B)

/-- Merging two tapes carrying `X` into one. -/
def merge (X : Mono S) : of (T := T) (bool := bool) [X, X] ⟶ of [X] :=
  homOf (OpenHypergraph.merge X) (rightMonogamous_merge X) (acyclic_merge X)

/-- The unit of merging: a tape carrying `X` along which nothing ever flows. -/
def zero (X : Mono S) : of (T := T) (bool := bool) [] ⟶ of [X] :=
  homOf (OpenHypergraph.unit X) (rightMonogamous_unit X) (acyclic_unit X)

/-- Branching on a Boolean: `X ⊗ bool ⊗ Y → X ⊗ Y + X ⊗ Y`. -/
def branch (X Y : Mono S) :
    of (T := T) (bool := bool) [X ++ bool :: Y] ⟶ of [X ++ Y, X ++ Y] :=
  homOf (box (T := tapeTheory T bool) (.branch X Y)) (monogamous_box _).2 (acyclic_box _)

/-- A string diagram `a → b` of `T`, on a single tape. -/
def ofDiagram {a b : Mono S} (f : Boundary.of (T := T) a ⟶ Boundary.of b) :
    of (T := T) (bool := bool) [a] ⟶ of [b] :=
  homOf (box (T := tapeTheory T bool) (.diagram f)) (monogamous_box _).2 (acyclic_box _)

/-- The sum of tape diagrams: side by side, the tapes of the first before those of the second. -/
def sum {A B A' B' : Poly S} (f : of (T := T) (bool := bool) A ⟶ of B)
    (g : of (T := T) (bool := bool) A' ⟶ of B') :
    of (T := T) (bool := bool) (A ++ A') ⟶ of (B ++ B') :=
  ⟨Boundary.tensorHom f.hom g.hom, by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction f using Boundary.hom_induction with | h F => ?_
    induction g using Boundary.hom_induction with | h G => ?_
    exact ⟨hf.1.tensor hg.1, hf.2.tensor hg.2⟩⟩

/-- `if b then f else g`: branch on the Boolean, run `f` or `g`, and merge the results. -/
def ite {X Y : Mono S} (f g : Boundary.of (T := T) X ⟶ Boundary.of Y) :
    of (T := T) (bool := bool) [bool :: X] ⟶ of [Y] :=
  branch [] X ≫ (sum (ofDiagram f) (ofDiagram g) : of (T := T) (bool := bool) ([X] ++ [X]) ⟶
    of ([Y] ++ [Y])) ≫ merge Y

end Tape

end Dataflow
