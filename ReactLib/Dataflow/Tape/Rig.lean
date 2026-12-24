/-
Tape diagrams up to the equations form a rig category.

The product of polynomials makes `TapeDiagram T bool` a monoidal category: the product of tape
diagrams `f : A → B` and `g : C → D` is `(f ▷ C) ≫ (B ◁ g)`. Here `f ▷ C` has one copy of `f`
for each monomial of `C`, added on the right of every tape of the copy, and `B ◁ g` has one copy
of `g` for each monomial of `B`, added on the left. The interchange law
(`Tape.whisker_interchange`) makes this product functorial. The sum of polynomials is a binary
coproduct, because merging and creating tapes are natural. The product distributes over these
coproducts on both sides (`IsMonoidalDistrib`).
-/
import Mathlib.CategoryTheory.Distributive.Monoidal
import Dataflow.Tape.Interchange

namespace Dataflow

open CategoryTheory MonoidalCategory Limits Poly

universe u

variable {S : Type} {Op : Type u}

namespace Tape

variable {T : Theory S Op} {bool : S}

open OpenHypergraph

/-- The object of a polynomial, in tapes over `T` with Boolean sort `bool`. -/
local notation "ob" => of (T := T) (bool := bool)

/-! ### Laws of whiskerings, up to equalities of boundaries -/

section laws

variable {a b : Poly S}

theorem castEq_rmap_rmap (B C : Poly S) (f : ob a ⟶ ob b) :
    CastEq (rmap C (rmap B f)) (rmap (mul B C) f) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (rightMul C (rightMul B F)) (rightMul (mul B C) F) rfl rfl
    (mul_assoc a B C) (mul_assoc b B C) (rightMul_rightMul (F := F) (B := B) (C := C))

theorem castEq_lmap_lmap (A B : Poly S) (f : ob a ⟶ ob b) :
    CastEq (lmap A (lmap B f)) (lmap (mul A B) f) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (leftMul A (leftMul B F)) (leftMul (mul A B) F) rfl rfl
    (mul_assoc A B a).symm (mul_assoc A B b).symm (leftMul_leftMul (F := F) (A := A) (B := B))

theorem castEq_rmap_lmap (A C : Poly S) (f : ob a ⟶ ob b) :
    CastEq (rmap C (lmap A f)) (lmap A (rmap C f)) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (rightMul C (leftMul A F)) (leftMul A (rightMul C F)) rfl rfl
    (mul_assoc A a C) (mul_assoc A b C) (rightMul_leftMul (F := F) (A := A) (C := C))

theorem castEq_lmap_one (f : ob a ⟶ ob b) : CastEq (lmap [[]] f) f := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (leftMul [[]] F) F rfl rfl (one_mul a) (one_mul b) (leftMul_one F)

theorem castEq_rmap_one (f : ob a ⟶ ob b) : CastEq (rmap [[]] f) f := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (rightMul [[]] F) F rfl rfl (mul_one a) (mul_one b) (rightMul_one F)

end laws

/-! ### Injections into sums -/

section injections

variable {X Y W : Poly S}

/-- The tapes of `X`, as the first tapes of `X + Y`; those of `Y` are created empty. -/
def inl' (X Y : Poly S) : ob X ⟶ ob (X ++ Y) := ofFn (appendL X Y) (getElem_appendL X Y)

/-- The tapes of `Y`, as the last tapes of `X + Y`; those of `X` are created empty. -/
def inr' (X Y : Poly S) : ob Y ⟶ ob (X ++ Y) := ofFn (appendR X Y) (getElem_appendR X Y)

theorem inl'_eq (X Y : Poly S) :
    inl' X Y = eqToHom (congrArg ob (List.append_nil X).symm) ≫ sum (𝟙 (ob X)) (zeroP Y) := by
  rw [eqToHom_eq_ofFn', id_eq_ofFn, zeroP, sum_ofFn, ofFn_comp_ofFn, inl']
  refine ofFn_eq_ofFn _ _ fun i => ?_
  rw [sumFn_val, dite_of_pos (by simp)]
  rfl

theorem inr'_eq (X Y : Poly S) : inr' X Y = sum (zeroP X) (𝟙 (ob Y)) := by
  rw [id_eq_ofFn, zeroP, sum_ofFn, inr']
  refine ofFn_eq_ofFn _ _ fun i => ?_
  rw [sumFn_val, dite_of_neg (by simp)]
  rfl

theorem inl'_mergeP (W : Poly S) : inl' W W ≫ mergeP W = 𝟙 (ob W) := by
  rw [inl', mergeP, ofFn_comp_ofFn, id_eq_ofFn]
  exact ofFn_congr _ _ fun i => mergeFn_appendL W i

theorem sum_inl'_inr'_mergeP (X Y : Poly S) :
    sum (inl' X Y) (inr' X Y) ≫ mergeP (X ++ Y) = 𝟙 (ob (X ++ Y)) := by
  rw [inl', inr', sum_ofFn, mergeP, ofFn_comp_ofFn, id_eq_ofFn]
  refine ofFn_congr _ _ fun i => ?_
  rcases append_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [sumFn_appendL, mergeFn_appendL]
  · rw [sumFn_appendR, mergeFn_appendR]

theorem eqToHom_sum_zeroP_mergeP (f : ob X ⟶ ob W) :
    eqToHom (congrArg ob (List.append_nil X).symm) ≫ sum f (zeroP W) ≫ mergeP W = f := by
  obtain ⟨hA, hB, e⟩ := castEq_sum_nil_right f
  have h1 : sum f (zeroP W) = sum f (𝟙 (ob [])) ≫ sum (𝟙 (ob W)) (zeroP W) := by
    rw [sum_comp_sum, Category.comp_id, Category.id_comp]
  have h2 : eqToHom (congrArg ob (List.append_nil X).symm) ≫ sum f (𝟙 (ob [])) =
      f ≫ eqToHom (congrArg ob (List.append_nil W).symm) := by
    calc _ = eqToHom (congrArg ob (List.append_nil X).symm) ≫
          (sum f (𝟙 (ob [])) ≫ eqToHom (congrArg of hB)) ≫ eqToHom (congrArg of hB).symm := by
          simp
      _ = _ := by rw [e]; simp
  have h3 := inl'_mergeP (T := T) (bool := bool) W
  rw [inl'_eq, Category.assoc] at h3
  rw [h1, Category.assoc, ← Category.assoc (eqToHom _), h2, Category.assoc, h3, Category.comp_id]

theorem sum_zeroP_comp_mergeP (g : ob Y ⟶ ob W) : sum (zeroP W) g ≫ mergeP W = g := by
  rw [show sum (zeroP W) g = sum (𝟙 (ob [])) g ≫ sum (zeroP W) (𝟙 (ob W)) by
    rw [sum_comp_sum, Category.id_comp, Category.comp_id], Category.assoc, sum_zeroP_mergeP]
  exact (Category.comp_id _).trans (castEq_sum_nil_left g).eq

/-- The first injection, followed by the copairing. -/
theorem inl'_desc (f : ob X ⟶ ob W) (g : ob Y ⟶ ob W) :
    TapeEq (inl' X Y ≫ sum f g ≫ mergeP W) f :=
  TapeEq.of_eq
    (by rw [inl'_eq, Category.assoc, ← Category.assoc (sum _ _), sum_comp_sum, Category.id_comp])
    (eqToHom_sum_zeroP_mergeP f).symm
    ((TapeEq.refl _).comp (((TapeEq.refl f).sum (zeroP_natural g)).comp (.refl _)))

/-- The second injection, followed by the copairing. -/
theorem inr'_desc (f : ob X ⟶ ob W) (g : ob Y ⟶ ob W) :
    TapeEq (inr' X Y ≫ sum f g ≫ mergeP W) g :=
  TapeEq.of_eq
    (by rw [inr'_eq, ← Category.assoc, sum_comp_sum, Category.id_comp])
    (sum_zeroP_comp_mergeP g).symm
    (((zeroP_natural f).sum (TapeEq.refl g)).comp (.refl _))

/-- A tape diagram out of a sum is the copairing of its restrictions. -/
theorem desc_uniq (m : ob (X ++ Y) ⟶ ob W) :
    TapeEq (sum (inl' X Y ≫ m) (inr' X Y ≫ m) ≫ mergeP W) m :=
  TapeEq.of_eq (by rw [← sum_comp_sum, Category.assoc])
    (by rw [← Category.assoc, sum_inl'_inr'_mergeP, Category.id_comp])
    ((TapeEq.refl (sum (inl' X Y) (inr' X Y))).comp (mergeP_natural m))

theorem lmap_inl'_distFn (A X Y : Poly S) :
    lmap A (inl' X Y) ≫ ofFn (T := T) (bool := bool) (distFn A X Y) (distFn_typed A X Y) =
      inl' (mul A X) (mul A Y) := by
  rw [inl', lmap_ofFn, ofFn_comp_ofFn, inl']
  refine ofFn_congr _ _ fun i => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A X).2 i
  rw [leftMulFn_posOf, distFn_posOf_appendL]

theorem lmap_inr'_distFn (A X Y : Poly S) :
    lmap A (inr' X Y) ≫ ofFn (T := T) (bool := bool) (distFn A X Y) (distFn_typed A X Y) =
      inr' (mul A X) (mul A Y) := by
  rw [inr', lmap_ofFn, ofFn_comp_ofFn, inr']
  refine ofFn_congr _ _ fun i => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A Y).2 i
  rw [leftMulFn_posOf, distFn_posOf_appendR]

theorem castEq_inl'_rmap (X Y C : Poly S) :
    CastEq (inl' (T := T) (bool := bool) (mul X C) (mul Y C)) (rmap C (inl' X Y)) := by
  unfold inl'
  rw [rmap_ofFn]
  refine castEq_ofFn _ _ rfl (append_mul X Y C).symm fun i => ?_
  obtain ⟨⟨x, z⟩, rfl⟩ := (bijective_posOf X C).2 i
  rw [Fin.cast_eq_self, rightMulFn_posOf, posOf_appendL_val]
  rfl

theorem castEq_inr'_rmap (X Y C : Poly S) :
    CastEq (inr' (T := T) (bool := bool) (mul X C) (mul Y C)) (rmap C (inr' X Y)) := by
  unfold inr'
  rw [rmap_ofFn]
  refine castEq_ofFn _ _ rfl (append_mul X Y C).symm fun i => ?_
  obtain ⟨⟨y, z⟩, rfl⟩ := (bijective_posOf Y C).2 i
  rw [Fin.cast_eq_self, rightMulFn_posOf, posOf_appendR_val]
  rfl

end injections

end Tape

namespace TapeDiagram

variable {T : Theory S Op} {bool : S}

open Tape

/-- The object of a polynomial, in tapes over `T` with Boolean sort `bool`. -/
local notation "ob" => Tape.of (T := T) (bool := bool)

/-- The polynomial of an object. -/
abbrev poly (X : TapeDiagram T bool) : Poly S := X.as.obj

/-! ### Tape diagrams up to the equations, from tape diagrams -/

section mk

variable {A B C A' B' : Poly S}

theorem mk_comp (f : ob A ⟶ ob B) (g : ob B ⟶ ob C) : mk (f ≫ g) = mk f ≫ mk g :=
  CategoryTheory.Functor.map_comp _ _ _

theorem mk_id (A : Poly S) : mk (𝟙 (ob A)) = 𝟙 (of (T := T) (bool := bool) A) :=
  CategoryTheory.Functor.map_id _ _

theorem mk_eq_mk {f g : ob A ⟶ ob B} : mk f = mk g ↔ TapeEq f g :=
  CategoryTheory.Quotient.functor_map_eq_iff _ f g

theorem exists_mk (f : of (T := T) (bool := bool) A ⟶ of B) : ∃ f' : ob A ⟶ ob B, mk f' = f :=
  Quot.exists_rep f

/-- Tape diagrams equal up to equalities of boundaries are equal up to equalities of objects. -/
theorem mk_comp_eqToHom {f : ob A ⟶ ob B} {g : ob A' ⟶ ob B'} (h : CastEq f g)
    (hA : of (T := T) (bool := bool) A = of A') (hB : of (T := T) (bool := bool) B = of B') :
    mk f ≫ eqToHom hB = eqToHom hA ≫ mk g := by
  obtain ⟨rfl, rfl, e⟩ := h
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e ⊢
  rw [e]

end mk

/-! ### The monoidal structure -/

instance : MonoidalCategoryStruct (TapeDiagram T bool) where
  tensorObj X Y := of (mul X.poly Y.poly)
  whiskerLeft X _ _ g := (TapeDiagram.whiskerLeft X.poly).map g
  whiskerRight f Y := (TapeDiagram.whiskerRight Y.poly).map f
  tensorUnit := of [[]]
  associator X Y Z := eqToIso (congrArg of (mul_assoc X.poly Y.poly Z.poly))
  leftUnitor X := eqToIso (congrArg of (one_mul X.poly))
  rightUnitor X := eqToIso (congrArg of (mul_one X.poly))

section struct

theorem associator_hom' (X Y Z : TapeDiagram T bool) :
    (α_ X Y Z).hom = eqToHom (show (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) from
      congrArg of (mul_assoc X.poly Y.poly Z.poly)) := rfl

theorem leftUnitor_hom' (X : TapeDiagram T bool) :
    (λ_ X).hom = eqToHom (show 𝟙_ _ ⊗ X = X from congrArg of (one_mul X.poly)) := rfl

theorem rightUnitor_hom' (X : TapeDiagram T bool) :
    (ρ_ X).hom = eqToHom (show X ⊗ 𝟙_ _ = X from congrArg of (mul_one X.poly)) := rfl

variable {X Y Z W X' Y' : TapeDiagram T bool}

theorem whiskerLeft_comp' (X : TapeDiagram T bool) (f : Y ⟶ Z) (g : Z ⟶ W) :
    X ◁ (f ≫ g) = X ◁ f ≫ X ◁ g :=
  (TapeDiagram.whiskerLeft _).map_comp f g

theorem whiskerRight_comp' (f : X ⟶ Y) (g : Y ⟶ Z) (W : TapeDiagram T bool) :
    (f ≫ g) ▷ W = f ▷ W ≫ g ▷ W :=
  (TapeDiagram.whiskerRight _).map_comp f g

theorem whiskerLeft_id' (X Y : TapeDiagram T bool) : X ◁ 𝟙 Y = 𝟙 (X ⊗ Y) :=
  (TapeDiagram.whiskerLeft _).map_id _

theorem id_whiskerRight' (X Y : TapeDiagram T bool) : 𝟙 X ▷ Y = 𝟙 (X ⊗ Y) :=
  (TapeDiagram.whiskerRight _).map_id _

theorem whiskerLeft_eqToHom' (X : TapeDiagram T bool) (h : Y = Z) :
    X ◁ eqToHom h = eqToHom (congrArg (X ⊗ ·) h) := by
  subst h
  exact whiskerLeft_id' X Y

theorem eqToHom_whiskerRight' (h : X = Y) (Z : TapeDiagram T bool) :
    eqToHom h ▷ Z = eqToHom (congrArg (· ⊗ Z) h) := by
  subst h
  exact id_whiskerRight' X Z

/-- The interchange law. -/
theorem whisker_exchange' (f : X ⟶ Y) (g : Z ⟶ W) : f ▷ Z ≫ Y ◁ g = X ◁ g ≫ f ▷ W := by
  obtain ⟨f, rfl⟩ := exists_mk (A := X.poly) (B := Y.poly) f
  obtain ⟨g, rfl⟩ := exists_mk (A := Z.poly) (B := W.poly) g
  exact (mk_comp _ _).symm.trans ((mk_eq_mk.2 (whisker_interchange f g)).trans (mk_comp _ _))

@[reassoc]
theorem whiskerRight_whiskerRight' (f : X ⟶ Y) (Z W : TapeDiagram T bool) :
    (f ▷ Z) ▷ W ≫ (α_ Y Z W).hom = (α_ X Z W).hom ≫ f ▷ (Z ⊗ W) := by
  obtain ⟨f, rfl⟩ := exists_mk (A := X.poly) (B := Y.poly) f
  exact mk_comp_eqToHom (castEq_rmap_rmap _ _ f) (congrArg of (mul_assoc _ _ _))
    (congrArg of (mul_assoc _ _ _))

@[reassoc]
theorem whiskerLeft_whiskerRight' (X : TapeDiagram T bool) (g : Y ⟶ Z) (W : TapeDiagram T bool) :
    (X ◁ g) ▷ W ≫ (α_ X Z W).hom = (α_ X Y W).hom ≫ X ◁ (g ▷ W) := by
  obtain ⟨g, rfl⟩ := exists_mk (A := Y.poly) (B := Z.poly) g
  exact mk_comp_eqToHom (castEq_rmap_lmap _ _ g) (congrArg of (mul_assoc _ _ _))
    (congrArg of (mul_assoc _ _ _))

@[reassoc]
theorem tensor_whiskerLeft' (X Y : TapeDiagram T bool) (h : Z ⟶ W) :
    (X ⊗ Y) ◁ h ≫ (α_ X Y W).hom = (α_ X Y Z).hom ≫ X ◁ Y ◁ h := by
  obtain ⟨h, rfl⟩ := exists_mk (A := Z.poly) (B := W.poly) h
  exact mk_comp_eqToHom (castEq_lmap_lmap _ _ h).symm (congrArg of (mul_assoc _ _ _))
    (congrArg of (mul_assoc _ _ _))

end struct

instance : MonoidalCategory (TapeDiagram T bool) where
  tensorHom_def _ _ := rfl
  id_tensorHom_id X Y := by
    show 𝟙 X ▷ Y ≫ X ◁ 𝟙 Y = _
    rw [id_whiskerRight', whiskerLeft_id', Category.id_comp]
  tensorHom_comp_tensorHom {X₁ Y₁ Z₁ X₂ Y₂ Z₂} f₁ f₂ g₁ g₂ := by
    show (f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ≫ g₁ ▷ Y₂ ≫ Z₁ ◁ g₂ = (f₁ ≫ g₁) ▷ X₂ ≫ Z₁ ◁ (f₂ ≫ g₂)
    rw [whiskerRight_comp', whiskerLeft_comp', Category.assoc, Category.assoc,
      ← Category.assoc (Y₁ ◁ f₂), ← whisker_exchange', Category.assoc]
  whiskerLeft_id := whiskerLeft_id'
  id_whiskerRight := id_whiskerRight'
  associator_naturality {X₁ X₂ X₃ Y₁ Y₂ Y₃} f₁ f₂ f₃ := by
    show ((f₁ ▷ X₂ ≫ Y₁ ◁ f₂) ▷ X₃ ≫ (Y₁ ⊗ Y₂) ◁ f₃) ≫ (α_ Y₁ Y₂ Y₃).hom =
      (α_ X₁ X₂ X₃).hom ≫ f₁ ▷ (X₂ ⊗ X₃) ≫ Y₁ ◁ (f₂ ▷ X₃ ≫ Y₂ ◁ f₃)
    rw [whiskerRight_comp', whiskerLeft_comp', Category.assoc, Category.assoc,
      tensor_whiskerLeft', whiskerLeft_whiskerRight'_assoc, whiskerRight_whiskerRight'_assoc]
  leftUnitor_naturality {X Y} f := by
    obtain ⟨f, rfl⟩ := exists_mk (A := X.poly) (B := Y.poly) f
    exact mk_comp_eqToHom (castEq_lmap_one f) (congrArg of (one_mul _)) (congrArg of (one_mul _))
  rightUnitor_naturality {X Y} f := by
    obtain ⟨f, rfl⟩ := exists_mk (A := X.poly) (B := Y.poly) f
    exact mk_comp_eqToHom (castEq_rmap_one f) (congrArg of (mul_one _)) (congrArg of (mul_one _))
  pentagon W X Y Z := by
    simp only [associator_hom', eqToHom_whiskerRight', whiskerLeft_eqToHom', eqToHom_trans]
  triangle X Y := by
    simp only [associator_hom', leftUnitor_hom', rightUnitor_hom', eqToHom_whiskerRight',
      whiskerLeft_eqToHom', eqToHom_trans]

/-! ### Binary coproducts -/

section coproducts

variable {A B : Poly S}

/-- The first injection into a sum. -/
def inl (A B : Poly S) : of (T := T) (bool := bool) A ⟶ of (A ++ B) := mk (inl' A B)

/-- The second injection into a sum. -/
def inr (A B : Poly S) : of (T := T) (bool := bool) B ⟶ of (A ++ B) := mk (inr' A B)

/-- The copairing: side by side, then merged. -/
noncomputable def desc {W : TapeDiagram T bool} (f : of A ⟶ W) (g : of B ⟶ W) : of (A ++ B) ⟶ W :=
  mk (sum (Quot.out f) (Quot.out g) ≫ mergeP W.poly)

theorem desc_mk {W : Poly S} (f : ob A ⟶ ob W) (g : ob B ⟶ ob W) :
    desc (mk f) (mk g) = mk (sum f g ≫ mergeP W) :=
  mk_eq_mk.2 ((TapeEq.sum (mk_eq_mk.1 (Quot.out_eq _)) (mk_eq_mk.1 (Quot.out_eq _))).comp
    (.refl _))

/-- The sum of two polynomials, as a binary cofan. -/
def cofan (A B : Poly S) : BinaryCofan (of (T := T) (bool := bool) A) (of B) :=
  BinaryCofan.mk (inl A B) (inr A B)

/-- The sum of two polynomials is their coproduct. -/
noncomputable def cofanIsColimit (A B : Poly S) : IsColimit (cofan (T := T) (bool := bool) A B) :=
  BinaryCofan.IsColimit.mk _ (fun f g => desc f g)
    (fun {W} f g => by
      obtain ⟨f, rfl⟩ := exists_mk (B := W.poly) f
      obtain ⟨g, rfl⟩ := exists_mk (B := W.poly) g
      show inl A B ≫ desc (mk f) (mk g) = mk f
      rw [desc_mk, inl, ← mk_comp]
      exact mk_eq_mk.2 (inl'_desc f g))
    (fun {W} f g => by
      obtain ⟨f, rfl⟩ := exists_mk (B := W.poly) f
      obtain ⟨g, rfl⟩ := exists_mk (B := W.poly) g
      show inr A B ≫ desc (mk f) (mk g) = mk g
      rw [desc_mk, inr, ← mk_comp]
      exact mk_eq_mk.2 (inr'_desc f g))
    (fun {W} f g m hl hr => by
      obtain ⟨m, rfl⟩ := exists_mk (A := A ++ B) (B := W.poly) m
      subst hl hr
      show mk m = desc (inl A B ≫ mk m) (inr A B ≫ mk m)
      rw [inl, inr, ← mk_comp, ← mk_comp, desc_mk]
      exact (mk_eq_mk.2 (desc_uniq m)).symm)

instance : HasBinaryCoproducts (TapeDiagram T bool) :=
  @hasBinaryCoproducts_of_hasColimit_pair _ _ fun {X Y} =>
    HasColimit.mk ⟨cofan X.poly Y.poly, cofanIsColimit X.poly Y.poly⟩

end coproducts

/-! ### Distributivity -/

section distrib

theorem isIso_mk_ofFn {A B : Poly S} {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    (hb : Function.Bijective f) : IsIso (mk (ofFn (T := T) (bool := bool) f hf)) := by
  let e := Equiv.ofBijective f hb
  have hg : ∀ j, A[e.symm j] = B[j] := fun j => by
    rw [← hf (e.symm j)]
    exact congrArg (B[·]) (e.apply_symm_apply j)
  refine ⟨mk (ofFn e.symm hg), ?_, ?_⟩
  · rw [← mk_comp, ofFn_comp_ofFn, ← mk_id, id_eq_ofFn]
    exact congrArg mk (ofFn_congr _ _ fun i => e.symm_apply_apply i)
  · rw [← mk_comp, ofFn_comp_ofFn, ← mk_id, id_eq_ofFn]
    exact congrArg mk (ofFn_congr _ _ fun j => e.apply_symm_apply j)

/-- Preserving the coproduct of two polynomials preserves all binary coproducts. -/
theorem preservesColimitsOfShape_pair (F : TapeDiagram T bool ⥤ TapeDiagram T bool)
    (h : ∀ A B : Poly S, IsColimit (BinaryCofan.mk (F.map (inl (T := T) (bool := bool) A B))
      (F.map (inr A B)))) :
    PreservesColimitsOfShape (Discrete WalkingPair) F where
  preservesColimit {K} := by
    have : PreservesColimit (pair (K.obj ⟨.left⟩) (K.obj ⟨.right⟩)) F :=
      preservesColimit_of_preserves_colimit_cocone (cofanIsColimit _ _)
        ((isColimitMapCoconeBinaryCofanEquiv F _ _).symm (h _ _))
    exact preservesColimit_of_iso_diagram F (diagramIsoPair K).symm

theorem isColimit_tensorLeft (X : TapeDiagram T bool) (A B : Poly S) :
    Nonempty (IsColimit (BinaryCofan.mk ((tensorLeft X).map (inl (T := T) (bool := bool) A B))
      ((tensorLeft X).map (inr A B)))) := by
  have := isIso_mk_ofFn (T := T) (bool := bool) (distFn_typed X.poly A B)
    (bijective_distFn X.poly A B)
  let e := @asIso _ _ _ _ (mk (ofFn (T := T) (bool := bool) (distFn X.poly A B)
    (distFn_typed X.poly A B))) this
  refine ⟨IsColimit.ofIsoColimit (cofanIsColimit (mul X.poly A) (mul X.poly B))
    (Cocone.ext e.symm ?_)⟩
  rintro ⟨⟨⟩⟩
  · refine (Iso.comp_inv_eq e).2 ?_
    show mk (inl' _ _) = mk (lmap X.poly (inl' A B)) ≫ mk _
    rw [← mk_comp, lmap_inl'_distFn]
  · refine (Iso.comp_inv_eq e).2 ?_
    show mk (inr' _ _) = mk (lmap X.poly (inr' A B)) ≫ mk _
    rw [← mk_comp, lmap_inr'_distFn]

theorem isColimit_tensorRight (X : TapeDiagram T bool) (A B : Poly S) :
    Nonempty (IsColimit (BinaryCofan.mk ((tensorRight X).map (inl (T := T) (bool := bool) A B))
      ((tensorRight X).map (inr A B)))) := by
  refine ⟨IsColimit.ofIsoColimit (cofanIsColimit (mul A X.poly) (mul B X.poly))
    (Cocone.ext (eqToIso (congrArg of (append_mul A B X.poly).symm)) ?_)⟩
  rintro ⟨⟨⟩⟩
  · have := mk_comp_eqToHom (castEq_inl'_rmap (T := T) (bool := bool) A B X.poly) rfl
      (congrArg of (append_mul A B X.poly).symm)
    rw [eqToHom_refl, Category.id_comp] at this
    exact this
  · have := mk_comp_eqToHom (castEq_inr'_rmap (T := T) (bool := bool) A B X.poly) rfl
      (congrArg of (append_mul A B X.poly).symm)
    rw [eqToHom_refl, Category.id_comp] at this
    exact this

/-- **Tape diagrams form a rig category**: the product distributes over the sum, which is a
coproduct. -/
instance : IsMonoidalDistrib (TapeDiagram T bool) where
  preservesBinaryCoproducts_tensorLeft X :=
    preservesColimitsOfShape_pair _ fun A B => (isColimit_tensorLeft X A B).some
  preservesBinaryCoproducts_tensorRight X :=
    preservesColimitsOfShape_pair _ fun A B => (isColimit_tensorRight X A B).some

end distrib

end TapeDiagram

end Dataflow
