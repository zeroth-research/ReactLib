/-
The interchange law of whiskerings of tape diagrams, up to the equations.

Whiskering `f : A → B` on the right by a polynomial `C` gives `f ▷ C`: one copy of `f` for each
monomial `Z` of `C`, with `Z` added on the right of every tape, as extra data that the copy
carries untouched. Whiskering `g : C → D` on the left by `A` gives `A ◁ g` in the same way, with
each monomial of `A` added on the left. The interchange law says that the two ways of composing
whiskerings agree: `(f ▷ C) ≫ (B ◁ g)` equals `(A ◁ g) ≫ (f ▷ D)` up to the equations
(`Tape.whisker_interchange`). By induction on `f` and on `g`, it reduces to generators: tape
diagrams of symmetries, merges and creations, which are natural, and pairs of boxes, which are the
equations between string diagrams and branches.
-/
import Dataflow.Tape.Naturality

namespace Dataflow

open CategoryTheory MonoidalCategory Poly

universe u

variable {S : Type} {Op : Type u}

/-! ### Positions in products -/

theorem getElem?_product_mul {α β : Type*} (l₁ : List α) (l₂ : List β) (x z : ℕ)
    (hx : x < l₁.length) (hz : z < l₂.length) :
    (l₁ ×ˢ l₂)[x * l₂.length + z]? = some (l₁[x], l₂[z]) := by
  induction l₁ generalizing x with
  | nil => simp at hx
  | cons a l₁ ih =>
    rw [List.product_cons]
    rcases x with _ | x
    · rw [List.getElem?_append_left (by simpa using hz)]
      simp [hz]
    · rw [List.getElem?_append_right (by rw [List.length_map, Nat.succ_mul]; omega),
        List.length_map, show (x + 1) * l₂.length + z - l₂.length = x * l₂.length + z by
          rw [Nat.succ_mul]; omega]
      simpa using ih x (by simpa using hx)

namespace Poly

theorem pairOf_mk (A C : Poly S) (x : Fin A.length) (z : Fin C.length)
    (h : (x : ℕ) * C.length + z < (mul A C).length) :
    pairOf A C ⟨x * C.length + z, h⟩ = (x, z) := by
  have := getElem?_product_mul (List.finRange A.length) (List.finRange C.length) x z
    (by simp) (by simp)
  rw [List.getElem?_eq_getElem (by rw [length_pairs]; simpa using h)] at this
  simpa [pairOf] using this

theorem posOf_val (A C : Poly S) (p : Fin A.length × Fin C.length) :
    (posOf A C p : ℕ) = p.1 * C.length + p.2 := by
  have h : (p.1 : ℕ) * C.length + p.2 < (mul A C).length := by
    rw [length_mul]
    have := Nat.mul_le_mul_right C.length (Nat.succ_le_of_lt p.1.isLt)
    rw [Nat.succ_mul] at this
    omega
  have := (bijective_pairOf A C).1 ((pairOf_posOf A C p).trans (pairOf_mk A C p.1 p.2 h).symm)
  exact congrArg Fin.val this

end Poly

namespace Tape

variable {T : Theory S Op} {bool : S}

open OpenHypergraph

/-- The object of a polynomial, in tapes over `T` with Boolean sort `bool`. -/
local notation "ob" => of (T := T) (bool := bool)

/-! ### Whiskerings, with polynomial boundaries -/

section maps

variable {A B C D E : Poly S}

/-- `f ▷ C`, whiskering by `C` on the right: one copy of `f` for each monomial `Z` of `C`, with
`Z` added on the right of every tape. -/
def rmap (C : Poly S) (f : ob A ⟶ ob B) : ob (mul A C) ⟶ ob (mul B C) :=
  (whiskerRightFunctor C).map f

/-- `A ◁ g`, whiskering by `A` on the left: one copy of `g` for each monomial `X` of `A`, with
`X` added on the left of every tape. -/
def lmap (A : Poly S) (g : ob C ⟶ ob D) : ob (mul A C) ⟶ ob (mul A D) :=
  (whiskerLeftFunctor A).map g

@[simp] theorem rmap_id (C A : Poly S) : rmap C (𝟙 (ob A)) = 𝟙 _ :=
  (whiskerRightFunctor C).map_id _

@[simp] theorem lmap_id (A C : Poly S) : lmap A (𝟙 (ob C)) = 𝟙 _ :=
  (whiskerLeftFunctor A).map_id _

@[simp] theorem rmap_comp (C : Poly S) (f : ob A ⟶ ob B) (f' : ob B ⟶ ob E) :
    rmap C (f ≫ f') = rmap C f ≫ rmap C f' :=
  (whiskerRightFunctor C).map_comp f f'

@[simp] theorem lmap_comp (A : Poly S) (g : ob C ⟶ ob D) (g' : ob D ⟶ ob E) :
    lmap A (g ≫ g') = lmap A g ≫ lmap A g' :=
  (whiskerLeftFunctor A).map_comp g g'

theorem rmap_ofFn (Q : Poly S) {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    rmap Q (ofFn (T := T) (bool := bool) f hf) = ofFn (rightMulFn Q f) (rightMulFn_typed Q hf) :=
  whiskerRightFunctor_map_ofFn Q hf

theorem lmap_ofFn (P : Poly S) {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    lmap P (ofFn (T := T) (bool := bool) f hf) = ofFn (leftMulFn P f) (leftMulFn_typed P hf) :=
  whiskerLeftFunctor_map_ofFn P hf

end maps

/-! ### Positions of whiskered tape diagrams of functions -/

section positions

variable {A B : Poly S}

theorem leftMulFn_posOf (P : Poly S) (f : Fin A.length → Fin B.length) (x : Fin P.length)
    (y : Fin A.length) : leftMulFn P f (posOf P A (x, y)) = posOf P B (x, f y) := by
  simp [leftMulFn]

theorem rightMulFn_posOf (Q : Poly S) (f : Fin A.length → Fin B.length) (x : Fin A.length)
    (z : Fin Q.length) : rightMulFn Q f (posOf A Q (x, z)) = posOf B Q (f x, z) := by
  simp [rightMulFn]

theorem posOf_appendL_val (A A' C : Poly S) (x : Fin A.length) (z : Fin C.length) :
    (posOf (A ++ A') C (appendL A A' x, z) : ℕ) = posOf A C (x, z) := by
  simp only [posOf_val]
  rfl

theorem posOf_appendR_val (A A' C : Poly S) (x : Fin A'.length) (z : Fin C.length) :
    (posOf (A ++ A') C (appendR A A' x, z) : ℕ) = (mul A C).length + posOf A' C (x, z) := by
  simp only [posOf_val, length_mul, appendR, Nat.add_mul]
  omega

end positions

/-! ### Whiskerings of sums -/

section sums

variable {a b a' b' : Poly S}

/-- Whiskering on the left by a sum is the sum of the whiskerings. -/
theorem castEq_lmap_append (A A' : Poly S) (f : ob a ⟶ ob b) :
    CastEq (lmap (A ++ A') f) (sum (lmap A f) (lmap A' f)) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact (castEq_homOf' (tensor (leftMul A F) (leftMul A' F)) (leftMul (A ++ A') F) rfl rfl
    (append_mul A A' a) (append_mul A A' b) (tensor_leftMul F A A')).symm

/-- Whiskering a sum on the right is the sum of the whiskerings. -/
theorem castEq_rmap_sum (C : Poly S) (f : ob a ⟶ ob b) (g : ob a' ⟶ ob b') :
    CastEq (sum (rmap C f) (rmap C g)) (rmap C (sum f g)) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  induction f using Boundary.hom_induction with | h F => ?_
  induction g using Boundary.hom_induction with | h G => ?_
  exact castEq_homOf' (tensor (rightMul C F) (rightMul C G)) (rightMul C (tensor F G)) rfl rfl
    (append_mul a a' C) (append_mul b b' C) (tensor_rightMul (C := C) (F := F) G)

/-- Whiskering on the right by a sum is the sum of the whiskerings, up to the left
distributor. -/
theorem rmap_append_comp (C C' : Poly S) (f : ob a ⟶ ob b) :
    rmap (C ++ C') f ≫ ofFn (distFn b C C') (distFn_typed b C C') =
      ofFn (distFn a C C') (distFn_typed a C C') ≫ sum (rmap C f) (rmap C' f) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact WideSubcategory.hom_ext (h := Quotient.sound (rightMul_append C C' F))

/-- Whiskering a sum on the left is the sum of the whiskerings, up to the left distributor. -/
theorem lmap_sum_comp (A : Poly S) (f : ob a ⟶ ob b) (g : ob a' ⟶ ob b') :
    lmap A (sum f g) ≫ ofFn (distFn A b b') (distFn_typed A b b') =
      ofFn (distFn A a a') (distFn_typed A a a') ≫ sum (lmap A f) (lmap A g) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  induction f using Boundary.hom_induction with | h F => ?_
  induction g using Boundary.hom_induction with | h G => ?_
  exact WideSubcategory.hom_ext (h := Quotient.sound (leftMul_tensor F G))

/-- The left distributor of a monomial is an identity. -/
theorem castEq_distFn_single (W : Mono S) (C C' : Poly S) :
    CastEq (ofFn (T := T) (bool := bool) (distFn [W] C C') (distFn_typed [W] C C'))
      (𝟙 (ob (mul [W] (C ++ C')))) := by
  rw [id_eq_ofFn]
  refine castEq_ofFn _ _ rfl (by simp [singleton_mul]) fun i => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf [W] (C ++ C')).2 i
  rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · rw [distFn_posOf_appendL]
    simp [posOf_val, appendL]
  · rw [distFn_posOf_appendR]
    simp [posOf_val, appendR, length_mul]

theorem CastEq.comp_of_id {A B C A' : Poly S} {d : ob A ⟶ ob B} (hd : CastEq d (𝟙 (ob A')))
    (X : ob B ⟶ ob C) : CastEq (d ≫ X) X := by
  obtain ⟨rfl, rfl, h⟩ := hd
  simp only [eqToHom_refl, Category.comp_id] at h
  subst h
  exact .of_eq (Category.id_comp X)

theorem CastEq.of_comp_id {A B C C' : Poly S} {d : ob B ⟶ ob C} (hd : CastEq d (𝟙 (ob C')))
    (X : ob A ⟶ ob B) : CastEq (X ≫ d) X := by
  obtain ⟨rfl, rfl, h⟩ := hd
  simp only [eqToHom_refl, Category.comp_id] at h
  subst h
  exact .of_eq (Category.comp_id X)

/-- Whiskering a tape diagram between monomials on the right by a sum is the sum of the
whiskerings. -/
theorem castEq_rmap_append_single {W W' : Mono S} (C C' : Poly S) (f : ob [W] ⟶ ob [W']) :
    CastEq (rmap (C ++ C') f) (sum (rmap C f) (rmap C' f)) :=
  ((CastEq.of_comp_id (castEq_distFn_single W' C C') _).symm.trans
    ((CastEq.of_eq (rmap_append_comp C C' f)).trans
      (CastEq.comp_of_id (castEq_distFn_single W C C') _)))

end sums

/-! ### Whiskering tape diagrams of functions -/

section discrete

variable {A B C C' : Poly S}

/-- All tape diagrams of functions from no tapes are equal. -/
theorem ofFn_eq_eqToHom_zeroP {A X : Poly S} (hA : A = []) {f : Fin A.length → Fin X.length}
    (hf : ∀ i, X[f i] = A[i]) :
    ofFn (T := T) (bool := bool) f hf = eqToHom (congrArg ob hA) ≫ zeroP X := by
  subst hA
  rw [eqToHom_refl, Category.id_comp]
  exact ofFn_nil_eq_zeroP hf

theorem castEq_rmap_swap (A A' C : Poly S) :
    CastEq (rmap C (swap (T := T) (bool := bool) A A')) (swap (mul A C) (mul A' C)) := by
  rw [swap_eq_ofFn, rmap_ofFn, swap_eq_ofFn]
  refine castEq_ofFn _ _ (append_mul A A' C) (append_mul A' A C) fun i => ?_
  obtain ⟨⟨x, z⟩, rfl⟩ := (bijective_posOf (A ++ A') C).2 i
  rcases append_cases x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hl := (posOf A C (j, z)).isLt
    simp only [rightMulFn_posOf, swapFnP_appendL, posOf_appendR_val, swapFnP_val, Fin.val_cast,
      posOf_appendL_val]
    arith_ifs
  · have hl := (posOf A' C (j, z)).isLt
    simp only [rightMulFn_posOf, swapFnP_appendR, posOf_appendL_val, swapFnP_val, Fin.val_cast,
      posOf_appendR_val]
    arith_ifs

theorem castEq_rmap_mergeP (A C : Poly S) :
    CastEq (rmap C (mergeP (T := T) (bool := bool) A)) (mergeP (mul A C)) := by
  rw [mergeP, rmap_ofFn]
  refine castEq_ofFn _ _ (append_mul A A C) rfl fun i => ?_
  obtain ⟨⟨x, z⟩, rfl⟩ := (bijective_posOf (A ++ A) C).2 i
  rcases append_cases x with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hl := (posOf A C (j, z)).isLt
    simp only [rightMulFn_posOf, mergeFn_appendL, mergeFn_val, Fin.val_cast, posOf_appendL_val]
    arith_ifs
  · have hl := (posOf A C (j, z)).isLt
    simp only [rightMulFn_posOf, mergeFn_appendR, mergeFn_val, Fin.val_cast, posOf_appendR_val]
    arith_ifs

theorem rmap_zeroP (A C : Poly S) :
    rmap C (zeroP (T := T) (bool := bool) A) = zeroP (mul A C) := by
  rw [zeroP, rmap_ofFn]
  exact ofFn_congr _ _ fun i => i.elim0

theorem lmap_swap_comp (A C C' : Poly S) :
    lmap A (swap (T := T) (bool := bool) C C') ≫ ofFn (distFn A C' C) (distFn_typed A C' C) =
      ofFn (distFn A C C') (distFn_typed A C C') ≫ swap (mul A C) (mul A C') := by
  rw [swap_eq_ofFn, lmap_ofFn, swap_eq_ofFn, ofFn_comp_ofFn, ofFn_comp_ofFn]
  refine ofFn_congr _ _ fun i => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A (C ++ C')).2 i
  rcases append_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [leftMulFn_posOf, swapFnP_appendL, distFn_posOf_appendR, distFn_posOf_appendL]
  · simp only [leftMulFn_posOf, swapFnP_appendR, distFn_posOf_appendR, distFn_posOf_appendL]

theorem lmap_mergeP (A C : Poly S) :
    lmap A (mergeP (T := T) (bool := bool) C) =
      ofFn (distFn A C C) (distFn_typed A C C) ≫ mergeP (mul A C) := by
  rw [mergeP, lmap_ofFn, mergeP, ofFn_comp_ofFn]
  refine ofFn_congr _ _ fun i => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A (C ++ C)).2 i
  rcases append_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [leftMulFn_posOf, mergeFn_appendL, distFn_posOf_appendL]
  · simp only [leftMulFn_posOf, mergeFn_appendR, distFn_posOf_appendR]

theorem lmap_nil_eq_ofFn {C D : Poly S} (g : ob C ⟶ ob D) :
    lmap [] g = ofFn (A := []) (B := []) (fun i => i.elim0) (fun i => i.elim0) := by
  obtain ⟨g, hg⟩ := g
  induction g using Boundary.hom_induction with | h G => ?_
  refine WideSubcategory.hom_ext (h := Quotient.sound (equiv_of_bijective
    { fV := fun p => p.1.elim0
      fE := fun p => p.1.elim0
      vlabel_fV := fun p => p.1.elim0
      elabel_fE := fun p => p.1.elim0
      src_fE := fun p => p.1.elim0
      tgt_fE := fun p => p.1.elim0 }
    ⟨fun p => p.1.elim0, fun q => q.elim0⟩ ⟨fun p => p.1.elim0, fun q => q.elim⟩
    ?_ ?_)) <;> simp [leftMul] <;> rfl

theorem lmap_nil {C D : Poly S} (g : ob C ⟶ ob D) : lmap [] g = 𝟙 (ob []) :=
  (lmap_nil_eq_ofFn g).trans ((id_eq_ofFn []).trans (ofFn_congr _ _ fun i => i.elim0)).symm

theorem rmap_nil {A B : Poly S} (f : ob A ⟶ ob B) :
    rmap [] f = ofFn (A := mul A []) (B := mul B []) (fun i => absurd i.isLt (by simp))
      (fun i => absurd i.isLt (by simp)) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  refine WideSubcategory.hom_ext (h := Quotient.sound (equiv_of_bijective
    { fV := fun p => p.2.elim0
      fE := fun p => p.2.elim0
      vlabel_fV := fun p => p.2.elim0
      elabel_fE := fun p => p.2.elim0
      src_fE := fun p => p.2.elim0
      tgt_fE := fun p => p.2.elim0 }
    ⟨fun p => p.2.elim0, fun q => absurd q.isLt (by simp)⟩ ⟨fun p => p.2.elim0, fun q => q.elim⟩
    ?_ ?_))
  all_goals refine (List.eq_nil_of_length_eq_zero ?_).trans (List.eq_nil_of_length_eq_zero ?_).symm
  all_goals (simp [rightMul]; try rfl)

end discrete

/-! ### The interchange law -/

/-- `f` and `g` interchange: `(f ▷ C) ≫ (B ◁ g)` equals `(A ◁ g) ≫ (f ▷ D)` up to the
equations. -/
def Interchange {A B C D : Poly S} (f : ob A ⟶ ob B) (g : ob C ⟶ ob D) : Prop :=
  TapeEq (rmap C f ≫ lmap B g) (lmap A g ≫ rmap D f)

namespace Interchange

variable {A B C D E A' B' C' D' : Poly S}

theorem id_left (A : Poly S) (g : ob C ⟶ ob D) : Interchange (𝟙 (ob A)) g := by
  unfold Interchange
  simp only [rmap_id, Category.id_comp, Category.comp_id]
  exact .refl _

theorem id_right (f : ob A ⟶ ob B) (C : Poly S) : Interchange f (𝟙 (ob C)) := by
  unfold Interchange
  simp only [lmap_id, Category.id_comp, Category.comp_id]
  exact .refl _

theorem comp_left {f : ob A ⟶ ob B} {f' : ob B ⟶ ob E} {g : ob C ⟶ ob D}
    (h : Interchange f g) (h' : Interchange f' g) : Interchange (f ≫ f') g := by
  unfold Interchange at *
  simp only [rmap_comp, Category.assoc]
  exact ((TapeEq.refl _).comp h').trans
    (.of_eq (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm (h.comp (.refl _)))

theorem comp_right {f : ob A ⟶ ob B} {g : ob C ⟶ ob D} {g' : ob D ⟶ ob E}
    (h : Interchange f g) (h' : Interchange f g') : Interchange f (g ≫ g') := by
  unfold Interchange at *
  simp only [lmap_comp, Category.assoc]
  exact (TapeEq.of_eq (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    (h.comp (.refl _))).trans ((TapeEq.refl _).comp h')

theorem sum_left {f : ob A ⟶ ob B} {f' : ob A' ⟶ ob B'} {g : ob C ⟶ ob D}
    (h : Interchange f g) (h' : Interchange f' g) : Interchange (sum f f') g :=
  TapeEq.of_castEq
    (((castEq_rmap_sum C f f').symm.comp (castEq_lmap_append B B' g)).trans
      (.of_eq (sum_comp_sum _ _ _ _)))
    (((castEq_lmap_append A A' g).comp (castEq_rmap_sum D f f').symm).trans
      (.of_eq (sum_comp_sum _ _ _ _)))
    (h.sum h')

theorem sum_right {f : ob A ⟶ ob B} {g : ob C ⟶ ob D} {g' : ob C' ⟶ ob D'}
    (h : Interchange f g) (h' : Interchange f g') : Interchange f (sum g g') := by
  obtain ⟨_, _, hde⟩ := exists_ofFn_inv (T := T) (bool := bool) (distFn_typed B D D')
    (bijective_distFn B D D')
  refine TapeEq.cancel_right hde (TapeEq.of_eq ?_ ?_
    ((TapeEq.refl (ofFn (distFn A C C') (distFn_typed A C C'))).comp (h.sum h')))
  · rw [Category.assoc, lmap_sum_comp, ← Category.assoc, rmap_append_comp, Category.assoc,
      sum_comp_sum]
  · rw [Category.assoc, rmap_append_comp, ← Category.assoc, lmap_sum_comp, Category.assoc,
      sum_comp_sum]

theorem swap_left (A A' : Poly S) (g : ob C ⟶ ob D) : Interchange (swap A A') g :=
  TapeEq.of_castEq ((castEq_rmap_swap A A' C).comp (castEq_lmap_append A' A g))
    (((castEq_lmap_append A A' g).comp (castEq_rmap_swap A A' D)).trans
      (.of_eq (sum_comp_swap _ _))) (.refl _)

theorem merge_left (A : Poly S) (g : ob C ⟶ ob D) : Interchange (mergeP A) g :=
  TapeEq.of_castEq ((castEq_rmap_mergeP A C).comp (.refl _))
    ((castEq_lmap_append A A g).comp (castEq_rmap_mergeP A D))
    (mergeP_natural _).symm

theorem zero_left (A : Poly S) (g : ob C ⟶ ob D) : Interchange (zeroP A) g :=
  TapeEq.of_eq (congrArg (fun x : ob [] ⟶ ob (mul A C) => x ≫ lmap A g) (rmap_zeroP A C))
    (by rw [lmap_nil, rmap_zeroP]; exact Category.id_comp _) (zeroP_natural (lmap A g))

theorem swap_right (C C' : Poly S) (f : ob A ⟶ ob B) : Interchange f (swap C C') := by
  obtain ⟨_, _, hde⟩ := exists_ofFn_inv (T := T) (bool := bool) (distFn_typed B C' C)
    (bijective_distFn B C' C)
  refine TapeEq.cancel_right hde (TapeEq.of_eq (g' := ofFn (distFn A C C') (distFn_typed A C C') ≫
    swap (mul A C) (mul A C') ≫ sum (rmap C' f) (rmap C f)) ?_ ?_ (.refl _))
  · rw [Category.assoc, lmap_swap_comp, ← Category.assoc, rmap_append_comp, Category.assoc,
      sum_comp_swap]
  · rw [Category.assoc, rmap_append_comp, ← Category.assoc, lmap_swap_comp, Category.assoc]

theorem merge_right (C : Poly S) (f : ob A ⟶ ob B) : Interchange f (mergeP C) :=
  TapeEq.of_eq
    (by rw [lmap_mergeP, ← Category.assoc, rmap_append_comp, Category.assoc])
    (by rw [lmap_mergeP, Category.assoc])
    ((TapeEq.refl (ofFn (distFn A C C) (distFn_typed A C C))).comp (mergeP_natural _))

theorem zero_right (C : Poly S) (f : ob A ⟶ ob B) : Interchange f (zeroP C) := by
  unfold Interchange
  rw [rmap_nil, zeroP, lmap_ofFn, lmap_ofFn, ofFn_comp_ofFn, ofFn_eq_eqToHom_zeroP (mul_nil A),
    ofFn_eq_eqToHom_zeroP (mul_nil A), Category.assoc]
  exact (TapeEq.refl _).comp (zeroP_natural _).symm

end Interchange

/-! ### Boxes against boxes -/

section boxes

theorem castEq_rmap_ofDiagram (Z : Mono S) {a b : Mono S}
    (h : Boundary.of (T := T) a ⟶ Boundary.of b) :
    CastEq (rmap [Z] (ofDiagram (bool := bool) h))
      (ofDiagram (a := a ++ Z) (b := b ++ Z) (h ▷ Boundary.of Z)) :=
  (castEq_whiskerRight_single Z _).trans (castEq_relabel_ofDiagram_right Z h)

theorem castEq_lmap_ofDiagram (W : Mono S) {a b : Mono S}
    (h : Boundary.of (T := T) a ⟶ Boundary.of b) :
    CastEq (lmap [W] (ofDiagram (bool := bool) h))
      (ofDiagram (a := W ++ a) (b := W ++ b) (Boundary.of W ◁ h)) :=
  (castEq_whiskerLeft_single W _).trans (castEq_relabel_ofDiagram_left W h)

theorem castEq_rmap_branch (Z X Y : Mono S) :
    CastEq (rmap [Z] (branch (T := T) (bool := bool) X Y)) (branch X (Y ++ Z)) :=
  (castEq_whiskerRight_single Z _).trans (castEq_relabel_branch_right Z X Y)

theorem castEq_lmap_branch (W X Y : Mono S) :
    CastEq (lmap [W] (branch (T := T) (bool := bool) X Y)) (branch (W ++ X) Y) :=
  (castEq_whiskerLeft_single W _).trans (castEq_relabel_branch_left W X Y)

theorem swapMidFn_val (P : Mono S) (i : Fin [P, P, P, P].length) :
    (swapMidFn P i : ℕ) = if (i : ℕ) = 1 then 2 else if (i : ℕ) = 2 then 1 else (i : ℕ) := by
  fin_cases i <;> rfl

theorem swapMid_swapMid (P : Mono S) :
    swapMid (T := T) (bool := bool) P ≫ swapMid P = 𝟙 _ := by
  rw [swapMid, ofFn_comp_ofFn, id_eq_ofFn]
  exact ofFn_congr _ _ fun i => by fin_cases i <;> rfl

theorem castEq_swapMid {P P' : Mono S} (h : P = P') :
    CastEq (swapMid (T := T) (bool := bool) P) (swapMid P') := by
  subst h
  exact .refl _

/-- The left distributor of two monomials over two monomials swaps the middle tapes. -/
theorem castEq_distFn_swapMid (P Q : Mono S) :
    CastEq (ofFn (T := T) (bool := bool) (distFn [P, P] [Q] [Q]) (distFn_typed [P, P] [Q] [Q]))
      (swapMid (P ++ Q)) := by
  refine castEq_ofFn _ _ rfl rfl fun i => ?_
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf [P, P] ([Q] ++ [Q])).2 i
  have hx := x.isLt
  simp only [List.length_cons, List.length_nil] at hx
  rcases append_cases y with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hj := j.isLt
    simp only [List.length_cons, List.length_nil] at hj
    rw [distFn_posOf_appendL]
    simp only [swapMidFn_val, Fin.val_cast, posOf_val, appendL, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd]
    split_ifs <;> omega
  · have hj := j.isLt
    simp only [List.length_cons, List.length_nil] at hj
    rw [distFn_posOf_appendR]
    simp only [swapMidFn_val, Fin.val_cast, posOf_val, appendR, List.length_append,
      List.length_cons, List.length_nil, length_mul, Nat.zero_add, Nat.reduceAdd]
    split_ifs <;> omega

namespace Interchange

theorem diagram_diagram {a b c d : Mono S} (h : Boundary.of (T := T) a ⟶ Boundary.of b)
    (k : Boundary.of (T := T) c ⟶ Boundary.of d) :
    Interchange (ofDiagram (bool := bool) h) (ofDiagram (bool := bool) k) :=
  TapeEq.of_castEq ((castEq_rmap_ofDiagram c h).comp (castEq_lmap_ofDiagram b k))
    ((castEq_lmap_ofDiagram a k).comp (castEq_rmap_ofDiagram d h))
    ((TapeEq.ax (.diagram_comp (a := a ++ c) (b := b ++ c) (c := b ++ d) (h ▷ Boundary.of c)
      (Boundary.of b ◁ k))).symm.trans
      (TapeEq.of_eq (congrArg (ofDiagram (a := a ++ c) (b := b ++ d))
        (whisker_exchange h k).symm) rfl
        (.ax (.diagram_comp (a := a ++ c) (b := a ++ d) (c := b ++ d) (Boundary.of a ◁ k)
          (h ▷ Boundary.of d)))))

theorem diagram_branch {a b : Mono S} (h : Boundary.of (T := T) a ⟶ Boundary.of b)
    (X Y : Mono S) : Interchange (ofDiagram (bool := bool) h) (branch X Y) := by
  have e : ∀ V : Mono S,
      CastEq (ofDiagram (bool := bool) (a := a ++ (X ++ V)) (b := b ++ (X ++ V))
          (h ▷ Boundary.of (X ++ V)))
        (ofDiagram (a := (a ++ X) ++ V) (b := (b ++ X) ++ V)
          ((h ▷ Boundary.of X) ▷ Boundary.of V)) := fun V =>
    (castEq_ofDiagram (List.append_assoc a X V) (List.append_assoc b X V)
      (Boundary.whiskerRight_tensor_eq h X V)).symm
  exact TapeEq.of_castEq
    (((castEq_rmap_ofDiagram _ h).trans (e (bool :: Y))).comp (castEq_lmap_branch b X Y))
    ((castEq_lmap_branch a X Y).comp ((castEq_rmap_append_single [X ++ Y] [X ++ Y] _).trans
      (((castEq_rmap_ofDiagram _ h).trans (e Y)).sum ((castEq_rmap_ofDiagram _ h).trans (e Y)))))
    (TapeEq.ax (.branch_left (a ++ X) (b ++ X) Y (h ▷ Boundary.of X))).symm

theorem branch_diagram (X Y : Mono S) {c d : Mono S}
    (k : Boundary.of (T := T) c ⟶ Boundary.of d) :
    Interchange (branch (T := T) (bool := bool) X Y) (ofDiagram k) := by
  have e : ∀ V : Mono S,
      CastEq (ofDiagram (bool := bool) (a := (X ++ V) ++ c) (b := (X ++ V) ++ d)
          (Boundary.of (X ++ V) ◁ k))
        (ofDiagram (a := X ++ (V ++ c)) (b := X ++ (V ++ d))
          (Boundary.of X ◁ Boundary.of V ◁ k)) := fun V =>
    (castEq_ofDiagram (List.append_assoc X V c).symm (List.append_assoc X V d).symm
      (Boundary.tensor_whiskerLeft_eq X V k)).symm
  have e' : CastEq (ofDiagram (bool := bool) (a := (X ++ ([bool] ++ Y)) ++ c)
        (b := (X ++ ([bool] ++ Y)) ++ d) (Boundary.of (X ++ ([bool] ++ Y)) ◁ k))
      (ofDiagram (a := X ++ ([bool] ++ (Y ++ c))) (b := X ++ ([bool] ++ (Y ++ d)))
        (Boundary.of X ◁ Boundary.of [bool] ◁ Boundary.of Y ◁ k)) :=
    (e ([bool] ++ Y)).trans (castEq_ofDiagram
      (congrArg (X ++ ·) (List.append_assoc [bool] Y c).symm)
      (congrArg (X ++ ·) (List.append_assoc [bool] Y d).symm)
      (Boundary.whiskerLeft_eq_of_eq X (List.append_assoc [bool] Y c).symm
        (List.append_assoc [bool] Y d).symm (Boundary.tensor_whiskerLeft_eq [bool] Y k))).symm
  exact TapeEq.of_castEq
    ((castEq_rmap_branch c X Y).comp ((castEq_lmap_append [X ++ Y] [X ++ Y] _).trans
      (((castEq_lmap_ofDiagram _ k).trans (e Y)).sum ((castEq_lmap_ofDiagram _ k).trans (e Y)))))
    (((castEq_lmap_ofDiagram _ k).trans e').comp (castEq_rmap_branch d X Y))
    (TapeEq.ax (.branch_right X (Y ++ c) (Y ++ d) (Boundary.of Y ◁ k)))

theorem branch_branch (X Y X' Y' : Mono S) :
    Interchange (branch (T := T) (bool := bool) X Y) (branch X' Y') := by
  obtain ⟨_, _, hde⟩ := exists_ofFn_inv (T := T) (bool := bool)
    (distFn_typed [X ++ Y, X ++ Y] [X' ++ Y'] [X' ++ Y']) (bijective_distFn _ _ _)
  refine TapeEq.cancel_right hde (TapeEq.of_castEq ?_ ?_
    ((TapeEq.ax (TapeAxiom.branch_branch (T := T) (bool := bool) X (Y ++ X') Y')).comp
      (TapeEq.refl (swapMid ((X ++ (Y ++ X')) ++ Y')))))
  · have hb := (castEq_lmap_branch (X ++ Y) X' Y').trans
      (castEq_branch (T := T) (bool := bool) (List.append_assoc X Y X') rfl)
    exact (((castEq_rmap_branch _ X Y).trans
      (castEq_branch rfl (List.append_assoc Y X' (bool :: Y')).symm)).comp
      (((castEq_lmap_append [X ++ Y] [X ++ Y] _).trans (hb.sum hb)).trans
        (CastEq.eqToHom_comp _).symm)).comp
      ((castEq_distFn_swapMid _ _).trans (castEq_swapMid (by simp)))
  · simp only [Category.assoc, swapMid_swapMid, Category.comp_id]
    refine ((CastEq.refl _).comp
      (CastEq.of_eq (rmap_append_comp [X' ++ Y'] [X' ++ Y'] (branch X Y)))).trans ?_
    refine ((CastEq.refl _).comp (CastEq.comp_of_id (castEq_distFn_single _ _ _) _)).trans ?_
    have hr := (castEq_rmap_branch (X' ++ Y') X Y).trans
      (castEq_branch (T := T) (bool := bool) rfl (List.append_assoc Y X' Y').symm)
    exact (((castEq_lmap_branch _ X' Y').trans (castEq_branch (by simp) rfl)).comp
      (((hr.sum hr).trans (CastEq.comp_eqToHom _).symm).trans
        (CastEq.eqToHom_comp _).symm)).trans (CastEq.eqToHom_comp _).symm

end Interchange

end boxes

/-- **Induction on tape diagrams**, by generators: a property of tape diagrams that holds for
identities, symmetries of two tapes, merging two tapes, creating a tape and boxes, and is closed
under composition and sums, holds for all of them. -/
theorem hom_induction₂ {Q : ∀ {A B : Poly S}, (ob A ⟶ ob B) → Prop}
    (hid : ∀ A : Poly S, Q (𝟙 (ob A)))
    (hswap : ∀ X Y : Mono S, Q (swap (T := T) (bool := bool) [X] [Y]))
    (hmerge : ∀ X : Mono S, Q (mergeP (T := T) (bool := bool) [X]))
    (hzero : ∀ X : Mono S, Q (zeroP (T := T) (bool := bool) [X]))
    (hbox : ∀ o : TapeOp T,
      Q (homOf (box (T := tapeTheory T bool) o) (monogamous_box _).2 (acyclic_box _)))
    (hcomp : ∀ {A B C : Poly S} (f : ob A ⟶ ob B) (g : ob B ⟶ ob C), Q f → Q g → Q (f ≫ g))
    (hsum : ∀ {A B A' B' : Poly S} (f : ob A ⟶ ob B) (g : ob A' ⟶ ob B'), Q f → Q g →
      Q (sum f g))
    {A B : Poly S} (f : ob A ⟶ ob B) : Q f := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  refine rightMonogamous_acyclic_induction
    (P := fun {a b} F => ∀ h h', Q (homOf (T := T) (bool := bool) (A := a) (B := b) F h h'))
    { equiv := fun {a b F G} e hP h h' => by
        have := hP ((rightMonogamous_iff_of_equiv e).2 h) ((acyclic_iff_of_equiv e).2 h')
        rwa [show homOf F _ _ = homOf G h h' from hom_injective (Quotient.sound e)] at this
      id := fun a _ _ => hid a
      swap := fun s t _ _ => hswap s t
      merge := fun s _ _ => by
        have := hmerge s
        rw [← merge_eq_mergeP] at this
        exact this
      unit := fun s _ _ => by
        have := hzero s
        rw [← zero_eq_zeroP] at this
        exact this
      box := fun o _ _ => hbox o
      compose := fun hF hF' hG hG' ihF ihG _ _ => hcomp _ _ (ihF hF hF') (ihG hG hG')
      tensor := fun hF hF' hG hG' ihF ihG _ _ => hsum _ _ (ihF hF hF') (ihG hG hG') }
    F hf.1 hf.2 hf.1 hf.2

/-- **The interchange law**: whiskering `f` by `C` on the right, then `g` by `B` on the left,
equals whiskering `g` by `A` on the left, then `f` by `D` on the right, up to the equations. -/
theorem whisker_interchange {A B C D : Poly S} (f : ob A ⟶ ob B) (g : ob C ⟶ ob D) :
    TapeEq (rmap C f ≫ lmap B g) (lmap A g ≫ rmap D f) := by
  show Interchange f g
  induction f using hom_induction₂ with
  | hid A => exact .id_left A g
  | hswap X Y => exact .swap_left _ _ g
  | hmerge X => exact .merge_left _ g
  | hzero X => exact .zero_left _ g
  | hcomp f f' ih ih' => exact ih.comp_left ih'
  | hsum f f' ih ih' => exact ih.sum_left ih'
  | hbox o =>
    induction g using hom_induction₂ with
    | hid C => exact .id_right _ C
    | hswap X Y => exact .swap_right _ _ _
    | hmerge X => exact .merge_right _ _
    | hzero X => exact .zero_right _ _
    | hcomp g g' ih ih' => exact ih.comp_right ih'
    | hsum g g' ih ih' => exact ih.sum_right ih'
    | hbox o' =>
      rcases o with ⟨X, Y⟩ | ⟨h⟩ <;> rcases o' with ⟨X', Y'⟩ | ⟨k⟩
      · exact .branch_branch X Y X' Y'
      · exact .branch_diagram X Y k
      · exact .diagram_branch h X' Y'
      · exact .diagram_diagram h k

end Tape

end Dataflow
