/-
The category of open hypergraphs over a theory: its objects are monomials, and its morphisms
`a ⟶ b` are the open hypergraphs from `a` to `b`, up to isomorphism.
-/
import Dataflow.OpenHypergraph.Laws

namespace Dataflow

open CategoryTheory

universe u

variable {S : Type} {Op : Type u}

/-- The objects of the category of open hypergraphs over `T`: monomials of sorts. A type synonym
of `Mono S`, so that the category instance stays off `List S` itself. -/
def Boundary {S : Type} {Op : Type u} (_T : Theory S Op) : Type := Mono S

namespace Boundary

variable {T : Theory S Op}

/-- A monomial, as an object of the category of open hypergraphs over `T`. -/
def of (a : Mono S) : Boundary T := a

/-- The monomial of an object. -/
def mono (a : Boundary T) : Mono S := a

@[simp] theorem mono_of (a : Mono S) : (of (T := T) a).mono = a := rfl

/-- Open hypergraphs up to isomorphism, with composition and identities, form a category. -/
instance : Category.{max 1 u} (Boundary T) where
  Hom a b := Quotient (OpenHypergraph.isoSetoid (T := T) a.mono b.mono)
  id a := ⟦OpenHypergraph.id a.mono⟧
  comp := Quotient.map₂ OpenHypergraph.compose
    (fun _ _ hF _ _ hG => OpenHypergraph.compose_congr hF hG)
  id_comp := by
    rintro a b ⟨F⟩
    exact Quotient.sound (OpenHypergraph.idCompose F).equiv
  comp_id := by
    rintro a b ⟨F⟩
    exact Quotient.sound (OpenHypergraph.composeId F).equiv
  assoc := by
    rintro a b c d ⟨F⟩ ⟨G⟩ ⟨H⟩
    exact Quotient.sound (OpenHypergraph.composeAssoc F G H).equiv

/-- The morphism of an open hypergraph. -/
def homOf {a b : Mono S} (F : OpenHypergraph T a b) : of (T := T) a ⟶ of b := ⟦F⟧

theorem homOf_comp {a b c : Mono S} (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) :
    homOf F ≫ homOf G = homOf (OpenHypergraph.compose F G) := rfl

theorem homOf_id (a : Mono S) : 𝟙 (of (T := T) a) = homOf (OpenHypergraph.id a) := rfl

/-- Two open hypergraphs have the same morphism exactly when they are isomorphic. -/
theorem homOf_eq_homOf {a b : Mono S} {F G : OpenHypergraph T a b} :
    homOf F = homOf G ↔ F ≈ G :=
  Quotient.eq

/-- Every morphism is the class of an open hypergraph. -/
theorem hom_induction {X Y : Boundary T} {P : (X ⟶ Y) → Prop}
    (h : ∀ F : OpenHypergraph T X.mono Y.mono, P (homOf F)) (f : X ⟶ Y) : P f :=
  Quotient.ind h f

/-- The tensor product of morphisms: open hypergraphs side by side, up to isomorphism. -/
def tensorHom {a b a' b' : Boundary T} (f : a ⟶ b) (g : a' ⟶ b') :
    of (T := T) (a.mono ++ a'.mono) ⟶ of (b.mono ++ b'.mono) :=
  Quotient.map₂ OpenHypergraph.tensor (fun _ _ hF _ _ hG => OpenHypergraph.tensor_congr hF hG) f g

/-- The interchange law of the tensor product, on morphisms. -/
theorem tensorHom_comp_tensorHom {a b c a' b' c' : Boundary T} (f : a ⟶ b) (g : b ⟶ c)
    (f' : a' ⟶ b') (g' : b' ⟶ c') :
    (tensorHom f f' ≫ tensorHom g g' : of (T := T) (a.mono ++ a'.mono) ⟶ of (c.mono ++ c'.mono)) =
      tensorHom (f ≫ g) (f' ≫ g') := by
  induction f using Quotient.ind
  induction g using Quotient.ind
  induction f' using Quotient.ind
  induction g' using Quotient.ind
  exact Quotient.sound (OpenHypergraph.interchange _ _ _ _).equiv

end Boundary

end Dataflow
