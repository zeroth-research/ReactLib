/-
Structural laws of tape diagrams: sums, symmetries, and tape diagrams of functions.

The sum of tape diagrams is the tensor product of open hypergraphs, so it inherits the symmetric
monoidal laws of `Boundary` up to equalities of boundaries. Tape diagrams of functions between
positions of tapes (`Tape.ofFn`) are compared by the positions they send each tape to.
-/
import Dataflow.Tape.Equations

namespace Dataflow

open CategoryTheory MonoidalCategory Poly

universe u

variable {S : Type} {Op : Type u}

/-! ### Arithmetic on positions -/

theorem dite_of_pos {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α} (h : c) :
    dite c t e = t h := by simp [h]

theorem dite_of_neg {c : Prop} [Decidable c] {α : Sort*} {t : c → α} {e : ¬c → α} (h : ¬c) :
    dite c t e = e h := by simp [h]

theorem ite_of_pos {c : Prop} [Decidable c] {α : Sort*} {t e : α} (h : c) : ite c t e = t := by
  simp [h]

theorem ite_of_neg {c : Prop} [Decidable c] {α : Sort*} {t e : α} (h : ¬c) : ite c t e = e := by
  simp [h]

/-- Resolve the conditionals of an arithmetic goal on positions whose conditions follow from the
hypotheses, then close it. -/
macro "arith_ifs" : tactic =>
  `(tactic| (simp (disch := omega) only [dite_of_pos, dite_of_neg, ite_of_pos, ite_of_neg] <;>
    omega))

namespace Tape

variable {T : Theory S Op} {bool : S}

open OpenHypergraph

/-- The object of a polynomial, in tapes over `T` with Boolean sort `bool`. -/
local notation "ob" => of (T := T) (bool := bool)

/-! ### Through the inclusion into open hypergraphs -/

theorem hom_injective {X Y : Tape T bool} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  WideSubcategory.hom_ext (h := h)

@[simp] theorem comp_hom' {X Y Z : Tape T bool} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

theorem eqToHom_hom' {X Y : Tape T bool} (h : X = Y) :
    (eqToHom h).hom = eqToHom (congrArg WideSubcategory.obj h) := by
  subst h
  rfl

theorem sum_hom {A B A' B' : Poly S} (f : ob A ⟶ ob B) (g : ob A' ⟶ ob B') :
    (sum f g).hom = (f.hom ⊗ₘ g.hom : Boundary.of A ⊗ Boundary.of A' ⟶ _) := rfl

theorem swap_hom (A B : Poly S) :
    (swap (T := T) (bool := bool) A B).hom = (β_ (Boundary.of A) (Boundary.of B)).hom := rfl

/-! ### Sums -/

variable {A B C D E F A' B' C' : Poly S}

theorem sum_comp_sum (f : ob A ⟶ ob B) (g : ob B ⟶ ob C) (f' : ob A' ⟶ ob B')
    (g' : ob B' ⟶ ob C') : sum f f' ≫ sum g g' = sum (f ≫ g) (f' ≫ g') :=
  hom_injective (Boundary.tensorHom_comp_tensorHom _ _ _ _)

theorem sum_id (A A' : Poly S) : sum (𝟙 (ob A)) (𝟙 (ob A')) = 𝟙 (ob (A ++ A')) :=
  hom_injective (Boundary.id_tensorHom_id' _ _)

theorem sum_comp_left (f : ob A ⟶ ob B) (g : ob B ⟶ ob C) (A' : Poly S) :
    sum (f ≫ g) (𝟙 (ob A')) = sum f (𝟙 (ob A')) ≫ sum g (𝟙 _) := by
  rw [sum_comp_sum, Category.comp_id]

theorem sum_comp_right (A : Poly S) (f : ob A' ⟶ ob B') (g : ob B' ⟶ ob C') :
    sum (𝟙 (ob A)) (f ≫ g) = sum (𝟙 _) f ≫ sum (𝟙 _) g := by
  rw [sum_comp_sum, Category.comp_id]

/-- The symmetry is natural. -/
theorem sum_comp_swap (f : ob A ⟶ ob B) (g : ob A' ⟶ ob B') :
    sum f g ≫ swap B B' = swap A A' ≫ sum g f :=
  hom_injective (BraidedCategory.braiding_naturality f.hom g.hom)

theorem castEq_sum_assoc (f : ob A ⟶ ob B) (g : ob C ⟶ ob D) (h : ob E ⟶ ob F) :
    CastEq (sum (sum f g) h) (sum f (sum g h)) := by
  refine ⟨List.append_assoc .., List.append_assoc .., hom_injective ?_⟩
  simp only [comp_hom', eqToHom_hom', sum_hom]
  exact associator_naturality f.hom g.hom h.hom

theorem castEq_sum_nil_right (f : ob A ⟶ ob B) : CastEq (sum f (𝟙 (ob []))) f := by
  refine ⟨List.append_nil _, List.append_nil _, hom_injective ?_⟩
  simp only [comp_hom', eqToHom_hom', sum_hom]
  exact rightUnitor_naturality f.hom

theorem castEq_sum_nil_left (f : ob A ⟶ ob B) : CastEq (sum (𝟙 (ob [])) f) f := by
  refine ⟨List.nil_append _, List.nil_append _, hom_injective ?_⟩
  simp only [comp_hom', eqToHom_hom', sum_hom]
  exact leftUnitor_naturality f.hom

/-! ### Tape diagrams of functions, by their values -/

theorem sumFn_val {f : Fin A.length → Fin B.length} {g : Fin A'.length → Fin B'.length}
    (i : Fin (A ++ A').length) :
    (sumFn f g i : ℕ) = if h : (i : ℕ) < A.length then (f ⟨i, h⟩ : ℕ)
      else B.length + g ⟨i - A.length, by have := i.isLt; simp at this; omega⟩ := by
  unfold sumFn
  split_ifs <;> rfl

theorem ofFn_eq_ofFn {f g : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    (hg : ∀ i, B[g i] = A[i]) (h : ∀ i, (f i : ℕ) = g i) :
    ofFn (T := T) (bool := bool) f hf = ofFn g hg :=
  ofFn_congr hf hg fun i => Fin.ext (h i)

/-- Tape diagrams of functions agreeing on positions, up to equalities of boundaries. -/
theorem castEq_ofFn {A' B' : Poly S} {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    {g : Fin A'.length → Fin B'.length} (hg : ∀ i, B'[g i] = A'[i]) (hA : A = A') (hB : B = B')
    (h : ∀ i : Fin A.length, (g (Fin.cast (congrArg List.length hA) i) : ℕ) = f i) :
    CastEq (ofFn (T := T) (bool := bool) f hf) (ofFn g hg) := by
  subst hA hB
  exact .of_eq (ofFn_eq_ofFn _ _ fun i => (h i).symm)

theorem eqToHom_eq_ofFn (h : A = B) :
    eqToHom (congrArg ob h) =
      ofFn (Fin.cast (congrArg List.length h)) (fun i => by subst h; rfl) := by
  subst h
  exact id_eq_ofFn A

theorem eqToHom_eq_ofFn' (h : ob A = ob B) :
    eqToHom h = ofFn (Fin.cast (congrArg List.length (of_injective h)))
      (fun i => by obtain rfl := of_injective h; rfl) := by
  obtain rfl := of_injective h
  exact id_eq_ofFn A

/-- The position, after swapping the tapes of `A` with those of `B`, of a position of `A ++ B`. -/
def swapFnP (A B : Poly S) (i : Fin (A ++ B).length) : Fin (B ++ A).length :=
  if h : (i : ℕ) < A.length then appendR B A ⟨i, h⟩
  else appendL B A ⟨i - A.length, by have := i.isLt; simp at this; omega⟩

theorem swapFnP_appendL (A B : Poly S) (j : Fin A.length) :
    swapFnP A B (appendL A B j) = appendR B A j := by
  simp [swapFnP, appendL]

theorem swapFnP_appendR (A B : Poly S) (j : Fin B.length) :
    swapFnP A B (appendR A B j) = appendL B A j := by
  simp [swapFnP, appendR, appendL]

theorem swapFnP_val (A B : Poly S) (i : Fin (A ++ B).length) :
    (swapFnP A B i : ℕ) = if (i : ℕ) < A.length then B.length + i else i - A.length := by
  unfold swapFnP
  split_ifs <;> rfl

theorem swapFnP_typed (A B : Poly S) (i : Fin (A ++ B).length) :
    (B ++ A)[swapFnP A B i] = (A ++ B)[i] := by
  rcases append_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [swapFnP_appendL, getElem_appendR, getElem_appendL]
  · simp only [swapFnP_appendR, getElem_appendL, getElem_appendR]

theorem swap_equiv_ofFnP (A B : Poly S) :
    OpenHypergraph.swap (T := tapeTheory T bool) A B ≈
      OpenHypergraph.ofFn (swapFnP A B) (swapFnP_typed A B) := by
  refine equiv_of_bijective
    { fV := Sum.elim (appendR B A) (appendL B A)
      fE := fun e => by rcases e with e | e
      vlabel_fV := by
        rintro (i | i)
        · exact getElem_appendR B A i
        · exact getElem_appendL B A i
      elabel_fE := fun e => by rcases e with e | e
      src_fE := fun e => by rcases e with e | e
      tgt_fE := fun e => by rcases e with e | e }
    (by
      convert (bijective_appendElim B A).comp (Equiv.sumComm _ _).bijective using 1
      funext x
      rcases x with x | x <;> rfl)
    ⟨fun e => by rcases e with e | e, fun e => e.elim⟩ ?_ ?_
  · show ((List.finRange A.length).map Sum.inl ++ (List.finRange B.length).map Sum.inr).map
        (Sum.elim (appendR B A) (appendL B A)) = (List.finRange (A ++ B).length).map (swapFnP A B)
    rw [finRange_append, List.map_append, List.map_append, List.map_map, List.map_map,
      List.map_map, List.map_map]
    congr 1
    · exact List.map_congr_left fun j _ => (swapFnP_appendL A B j).symm
    · exact List.map_congr_left fun j _ => (swapFnP_appendR A B j).symm
  · show ((List.finRange B.length).map Sum.inr ++ (List.finRange A.length).map Sum.inl).map
        (Sum.elim (appendR B A) (appendL B A)) = List.finRange (B ++ A).length
    rw [finRange_append, List.map_append, List.map_map, List.map_map]
    rfl

/-- The symmetry, as the tape diagram of a function. -/
theorem swap_eq_ofFn (A B : Poly S) :
    swap (T := T) (bool := bool) A B = ofFn (swapFnP A B) (swapFnP_typed A B) :=
  hom_injective (Quotient.sound (swap_equiv_ofFnP A B))

theorem mergeFn_appendL (A : Poly S) (j : Fin A.length) : mergeFn A (appendL A A j) = j := by
  simp [mergeFn, appendL]

theorem mergeFn_appendR (A : Poly S) (j : Fin A.length) : mergeFn A (appendR A A j) = j := by
  simp [mergeFn, appendR]

/-- Merging is natural with respect to tape diagrams of functions. -/
theorem sum_ofFn_comp_mergeP {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    sum (ofFn (T := T) (bool := bool) f hf) (ofFn f hf) ≫ mergeP B = mergeP A ≫ ofFn f hf := by
  rw [sum_ofFn, mergeP, mergeP, ofFn_comp_ofFn, ofFn_comp_ofFn]
  refine ofFn_congr _ _ fun i => ?_
  rcases append_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [sumFn_appendL, mergeFn_appendL]
  · simp only [sumFn_appendR, mergeFn_appendR]

/-- Every tape diagram from no tapes is the creation of empty tapes. -/
theorem ofFn_nil_eq_zeroP {f : Fin ([] : Poly S).length → Fin B.length}
    (hf : ∀ i, B[f i] = ([] : Poly S)[i]) : ofFn (T := T) (bool := bool) f hf = zeroP B :=
  ofFn_congr _ _ fun i => i.elim0

theorem zeroP_comp_ofFn {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    zeroP A ≫ ofFn (T := T) (bool := bool) f hf = zeroP B := by
  rw [zeroP, ofFn_comp_ofFn, ofFn_nil_eq_zeroP]

theorem merge_eq_mergeP (X : Mono S) :
    merge (T := T) (bool := bool) X = mergeP [X] :=
  (hom_injective (Quotient.sound (merge_equiv_ofFn X))).trans
    (ofFn_eq_ofFn _ _ fun i => by fin_cases i <;> rfl)

theorem zero_eq_zeroP (X : Mono S) : zero (T := T) (bool := bool) X = zeroP [X] :=
  (hom_injective (Quotient.sound (unit_equiv_ofFn X))).trans (ofFn_nil_eq_zeroP _)

/-! ### Exchanging the middle tapes -/

/-- `(A + A') + (B + B') → (A + B) + (A' + B')`: the tapes of `A'` cross those of `B`. -/
def interchange (A A' B B' : Poly S) : ob ((A ++ A') ++ (B ++ B')) ⟶ ob ((A ++ B) ++ (A' ++ B')) :=
  eqToHom (congrArg ob (List.append_assoc A A' (B ++ B'))) ≫
    sum (𝟙 (ob A)) (eqToHom (congrArg ob (List.append_assoc A' B B').symm)) ≫
    sum (𝟙 (ob A)) (sum (swap A' B) (𝟙 (ob B'))) ≫
    sum (𝟙 (ob A)) (eqToHom (congrArg ob (List.append_assoc B A' B'))) ≫
    eqToHom (congrArg ob (List.append_assoc A B (A' ++ B')).symm)

theorem interchange_hom (A A' B B' : Poly S) :
    (interchange (T := T) (bool := bool) A A' B B').hom =
      tensorμ (Boundary.of A) (Boundary.of A') (Boundary.of B) (Boundary.of B') := by
  simp only [interchange, comp_hom', sum_hom, eqToHom_hom']
  rfl

/-- Exchanging the middle tapes is natural. -/
theorem sum_sum_comp_interchange {A A' C C' : Poly S} (f : ob A ⟶ ob B) (f' : ob A' ⟶ ob B')
    (g : ob C ⟶ ob D) (g' : ob C' ⟶ ob D') :
    sum (sum f f') (sum g g') ≫ interchange B B' D D' =
      interchange A A' C C' ≫ sum (sum f g) (sum f' g') :=
  hom_injective (by
    simp only [comp_hom', sum_hom, interchange_hom]
    exact tensorμ_natural f.hom f'.hom g.hom g'.hom)

/-- Merging two copies of `A + A'` is exchanging the middle tapes, then merging two copies of `A`
and two copies of `A'`. -/
theorem mergeP_append (A A' : Poly S) :
    mergeP (T := T) (bool := bool) (A ++ A') =
      interchange A A' A A' ≫ sum (mergeP A) (mergeP A') := by
  simp only [interchange, eqToHom_eq_ofFn', swap_eq_ofFn, id_eq_ofFn, sum_ofFn, ofFn_comp_ofFn,
    mergeP]
  refine ofFn_eq_ofFn _ _ fun i => ?_
  have hi := i.isLt
  simp only [List.length_append] at hi
  simp only [sumFn_val, Fin.val_cast, swapFnP_val, mergeFn_val, List.length_append]
  generalize (i : ℕ) = n at hi ⊢
  rcases Nat.lt_or_ge n A.length with h1 | h1 <;>
  rcases Nat.lt_or_ge n (A.length + A'.length) with h2 | h2 <;>
  rcases Nat.lt_or_ge n (A.length + A'.length + A.length) with h3 | h3 <;> arith_ifs

end Tape

end Dataflow
