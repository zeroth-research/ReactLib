/-
Open hypergraphs over a theory form a symmetric monoidal category.

The tensor product of objects is concatenation of monomials, and that of morphisms is the
tensor product of open hypergraphs. Concatenation is strictly associative and unital, but only
up to propositional equality: the associators and unitors are the identities `eqToHom` along
`List.append_assoc`, `List.nil_append` and `List.append_nil`, so the category is strict monoidal
in all but name. The braiding is given by the symmetries `swap a b`.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Dataflow.OpenHypergraph.Category
import Dataflow.OpenHypergraph.Symmetric

namespace Dataflow

open CategoryTheory MonoidalCategory

universe u

variable {S : Type} {Op : Type u}

namespace Boundary

variable {T : Theory S Op}

/-! ### Morphisms as open hypergraphs -/

theorem id_eq_homOf (X : Boundary T) : 𝟙 X = homOf (OpenHypergraph.id X.mono) := rfl

/-- A naturality square between identities along equalities of objects commutes when the open
hypergraphs along its sides are isomorphic. -/
theorem homOf_comp_eqToHom_eq {a b a' b' : Mono S} {F : OpenHypergraph T a b}
    {G : OpenHypergraph T a' b'} (ha : a = a') (hb : b = b')
    (h : F.cast ha rfl ≈ G.cast rfl hb.symm) :
    homOf F ≫ eqToHom (congrArg (of (T := T)) hb) = eqToHom (congrArg of ha) ≫ homOf G := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  exact Quotient.sound h

/-- An open hypergraph between identities along equalities of objects changes boundary. -/
theorem eqToHom_comp_homOf_comp_eqToHom {a b a' b' : Mono S} (F : OpenHypergraph T a b)
    (ha : a' = a) (hb : b = b') :
    eqToHom (congrArg (of (T := T)) ha) ≫ homOf F ≫ eqToHom (congrArg of hb) =
      homOf (F.cast ha.symm hb) := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]

/-- Two open hypergraphs composed through an identity along an equality of objects. -/
theorem homOf_comp_eqToHom_comp_homOf {a b b' c : Mono S} (F : OpenHypergraph T a b)
    (G : OpenHypergraph T b' c) (h : b = b') :
    homOf F ≫ eqToHom (congrArg (of (T := T)) h) ≫ homOf G =
      homOf (OpenHypergraph.compose (F.cast rfl h) G) := by
  subst h
  simp only [eqToHom_refl, Category.id_comp]
  rfl

/-- Changing the boundary of isomorphic open hypergraphs along the same equalities. -/
def _root_.Dataflow.OpenHypergraph.Iso.cast {a b a' b' : Mono S} {F G : OpenHypergraph T a b}
    (e : OpenHypergraph.Iso F G) (ha : a = a') (hb : b = b') :
    OpenHypergraph.Iso (F.cast ha hb) (G.cast ha hb) :=
  ⟨e.iso, e.inputs_eq, e.outputs_eq⟩

/-! ### The monoidal structure -/

/-- The tensor product of objects is concatenation; that of morphisms is the tensor product of
open hypergraphs. Associators and unitors are identities along equalities of monomials. -/
instance : MonoidalCategoryStruct (Boundary T) where
  tensorObj X Y := of (X.mono ++ Y.mono)
  whiskerLeft X _ _ f := tensorHom (𝟙 X) f
  whiskerRight f Y := tensorHom f (𝟙 Y)
  tensorHom f g := tensorHom f g
  tensorUnit := of []
  associator X Y Z := eqToIso (congrArg of (List.append_assoc X.mono Y.mono Z.mono))
  leftUnitor X := eqToIso (congrArg of (List.nil_append X.mono))
  rightUnitor X := eqToIso (congrArg of (List.append_nil X.mono))

theorem tensorObj_def (X Y : Boundary T) : X ⊗ Y = of (X.mono ++ Y.mono) := rfl

theorem tensorUnit_def : 𝟙_ (Boundary T) = of [] := rfl

theorem homOf_tensorHom {a b a' b' : Mono S} (F : OpenHypergraph T a b)
    (G : OpenHypergraph T a' b') :
    (homOf F ⊗ₘ homOf G : of a ⊗ of a' ⟶ of b ⊗ of b') = homOf (OpenHypergraph.tensor F G) :=
  rfl

theorem associator_hom (X Y Z : Boundary T) :
    (α_ X Y Z).hom = eqToHom (show (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) from
      congrArg of (List.append_assoc X.mono Y.mono Z.mono)) := rfl

theorem associator_inv (X Y Z : Boundary T) :
    (α_ X Y Z).inv = eqToHom (show X ⊗ (Y ⊗ Z) = (X ⊗ Y) ⊗ Z from
      (congrArg of (List.append_assoc X.mono Y.mono Z.mono)).symm) := rfl

theorem leftUnitor_hom (X : Boundary T) :
    (λ_ X).hom = eqToHom (show 𝟙_ (Boundary T) ⊗ X = X from
      congrArg of (List.nil_append X.mono)) := rfl

theorem rightUnitor_hom (X : Boundary T) :
    (ρ_ X).hom = eqToHom (show X ⊗ 𝟙_ (Boundary T) = X from
      congrArg of (List.append_nil X.mono)) := rfl

theorem id_tensorHom_id' (X Y : Boundary T) : (𝟙 X ⊗ₘ 𝟙 Y : X ⊗ Y ⟶ X ⊗ Y) = 𝟙 (X ⊗ Y) :=
  Quotient.sound (OpenHypergraph.tensor_id X.mono Y.mono)

/-- The tensor product of identities along equalities of objects. -/
theorem eqToHom_tensorHom_eqToHom {X X' Y Y' : Boundary T} (h : X = X') (h' : Y = Y') :
    (eqToHom h ⊗ₘ eqToHom h' : X ⊗ Y ⟶ X' ⊗ Y') = eqToHom (by rw [h, h']) := by
  subst h h'
  simp only [eqToHom_refl]
  exact id_tensorHom_id' X Y

theorem eqToHom_tensorHom_id {X X' : Boundary T} (h : X = X') (Y : Boundary T) :
    (eqToHom h ⊗ₘ 𝟙 Y : X ⊗ Y ⟶ X' ⊗ Y) = eqToHom (by rw [h]) := by
  rw [← eqToHom_refl _ rfl, eqToHom_tensorHom_eqToHom]

theorem id_tensorHom_eqToHom (X : Boundary T) {Y Y' : Boundary T} (h : Y = Y') :
    (𝟙 X ⊗ₘ eqToHom h : X ⊗ Y ⟶ X ⊗ Y') = eqToHom (by rw [h]) := by
  rw [← eqToHom_refl _ rfl, eqToHom_tensorHom_eqToHom]

/-- Open hypergraphs over `T` form a monoidal category. -/
instance : MonoidalCategory (Boundary T) :=
  .ofTensorHom
    (id_tensorHom_id := id_tensorHom_id')
    (id_tensorHom := fun _ _ _ _ => rfl)
    (tensorHom_id := fun _ _ => rfl)
    (tensorHom_comp_tensorHom := fun f₁ f₂ g₁ g₂ => tensorHom_comp_tensorHom f₁ g₁ f₂ g₂)
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      induction f₁ using hom_induction with | h F₁ => ?_
      induction f₂ using hom_induction with | h F₂ => ?_
      induction f₃ using hom_induction with | h F₃ => ?_
      exact homOf_comp_eqToHom_eq (List.append_assoc _ _ _) (List.append_assoc _ _ _)
        ((OpenHypergraph.tensorAssoc F₁ F₂ F₃).cast rfl (List.append_assoc _ _ _).symm).equiv)
    (leftUnitor_naturality := by
      intro X Y f
      induction f using hom_induction with | h F => ?_
      exact homOf_comp_eqToHom_eq (F := OpenHypergraph.tensor (OpenHypergraph.id []) F)
        (List.nil_append _) (List.nil_append _)
        ((OpenHypergraph.idNilTensor F).cast rfl rfl).equiv)
    (rightUnitor_naturality := by
      intro X Y f
      induction f using hom_induction with | h F => ?_
      exact homOf_comp_eqToHom_eq (F := OpenHypergraph.tensor F (OpenHypergraph.id []))
        (List.append_nil _) (List.append_nil _)
        ((OpenHypergraph.tensorIdNil F).cast rfl (List.append_nil _).symm).equiv)
    (pentagon := by
      intro W X Y Z
      simp only [associator_hom, eqToHom_tensorHom_id, id_tensorHom_eqToHom, eqToHom_trans])
    (triangle := by
      intro X Y
      simp only [associator_hom, leftUnitor_hom, rightUnitor_hom, eqToHom_tensorHom_id,
        id_tensorHom_eqToHom, eqToHom_trans])

/-! ### The symmetry -/

/-- The braiding `X ⊗ Y ≅ Y ⊗ X`, which crosses the wires of `X` over those of `Y`. -/
def braiding (X Y : Boundary T) : X ⊗ Y ≅ Y ⊗ X where
  hom := homOf (OpenHypergraph.swap X.mono Y.mono)
  inv := homOf (OpenHypergraph.swap Y.mono X.mono)
  hom_inv_id := Quotient.sound (OpenHypergraph.swap_swap X.mono Y.mono)
  inv_hom_id := Quotient.sound (OpenHypergraph.swap_swap Y.mono X.mono)

/-- Open hypergraphs over `T` form a symmetric monoidal category. -/
instance : SymmetricCategory (Boundary T) where
  braiding := braiding
  braiding_naturality_right X Y Z f := by
    induction f using hom_induction with
    | h F => exact Quotient.sound (OpenHypergraph.swap_natural (OpenHypergraph.id X.mono) F)
  braiding_naturality_left f Z := by
    induction f using hom_induction with
    | h F => exact Quotient.sound (OpenHypergraph.swap_natural F (OpenHypergraph.id Z.mono))
  hexagon_forward X Y Z :=
    (eqToHom_comp_homOf_comp_eqToHom (OpenHypergraph.swap X.mono (Y.mono ++ Z.mono))
        (List.append_assoc X.mono Y.mono Z.mono) (List.append_assoc Y.mono Z.mono X.mono)).trans
      ((Quotient.sound (Setoid.symm (OpenHypergraph.hexagon_forward X.mono Y.mono Z.mono))).trans
        (homOf_comp_eqToHom_comp_homOf _ _ (List.append_assoc Y.mono X.mono Z.mono)).symm)
  hexagon_reverse X Y Z :=
    (eqToHom_comp_homOf_comp_eqToHom (OpenHypergraph.swap (X.mono ++ Y.mono) Z.mono)
        (List.append_assoc X.mono Y.mono Z.mono).symm
        (List.append_assoc Z.mono X.mono Y.mono).symm).trans
      ((Quotient.sound (Setoid.symm (OpenHypergraph.hexagon_reverse X.mono Y.mono Z.mono))).trans
        (homOf_comp_eqToHom_comp_homOf _ _ (List.append_assoc X.mono Z.mono Y.mono).symm).symm)
  symmetry X Y := (braiding X Y).hom_inv_id

end Boundary

end Dataflow
