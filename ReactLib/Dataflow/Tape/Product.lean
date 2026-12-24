/-
The product of tape diagrams, up to isomorphism.

The product of polynomials `A ⊗ C` lists the concatenations `X ++ Z` of a monomial `X` of `A`
and a monomial `Z` of `C`, in lexicographic order: one block for each monomial of `A`. It is
associative, with unit `[[]]` and zero `[]`, and distributes over the sum `++` of polynomials:
on the right on the nose, and on the left up to a permutation.

The product of tape diagrams is built from whiskerings, which add data on every tape:

* `A ◁ F` puts a copy of `F` on each monomial `X` of `A`, with `X` added on the left of every
  tape of the copy: the product graph `Fin A.length × V`;
* `F ▷ C` puts a copy of `F` on each monomial `Z` of `C`, with `Z` added on the right of every
  tape: the product graph `V × Fin C.length`.

On a hyperedge, adding a monomial on either side is a morphism of the theory of tapes: a branch
`X ⊗ bool ⊗ Y` grows into a branch on more data, and a string diagram is whiskered in the
monoidal category of open hypergraphs over `T`.

Up to isomorphism, whiskerings preserve identities, composition and sums, and they are
associative and unital. The product of tape diagrams `F ⊗ G = (F ▷ C) ; (B ◁ G)` is not a
bifunctor up to isomorphism, however: whiskering duplicates hyperedges, so that the two ways of
interchanging `F` and `G` differ. Interchange only holds modulo the equations of tapes.
-/
import Dataflow.Tape.Basic
import Dataflow.OpenHypergraph.Decomposition
import Dataflow.OpenHypergraph.Monoidal

namespace Dataflow

open CategoryTheory MonoidalCategory Hypergraph

universe u

variable {S : Type} {Op : Type u}

/-! ### The product of polynomials -/

namespace Poly

/-- The product of polynomials: the concatenations `X ++ Z` of a monomial `X` of `A` and a
monomial `Z` of `C`, in lexicographic order. -/
def mul (A C : Poly S) : Poly S := (A ×ˢ C).map fun p => p.1 ++ p.2

theorem mul_cons (X : Mono S) (A C : Poly S) : mul (X :: A) C = C.map (X ++ ·) ++ mul A C := by
  simp [mul, List.map_map, Function.comp_def]

@[simp] theorem nil_mul (C : Poly S) : mul [] C = [] := rfl

@[simp] theorem mul_nil (A : Poly S) : mul A [] = [] := by simp [mul]

theorem length_mul (A C : Poly S) : (mul A C).length = A.length * C.length := by
  simp [mul, List.length_product]

theorem append_mul (A B C : Poly S) : mul (A ++ B) C = mul A C ++ mul B C := by
  induction A with
  | nil => rfl
  | cons X A ih => rw [List.cons_append, mul_cons, mul_cons, ih, List.append_assoc]

/-- The product of the images of two lists. -/
theorem map_product {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → Mono S)
    (g : β → Mono S) : (l₁ ×ˢ l₂).map (fun p => f p.1 ++ g p.2) = mul (l₁.map f) (l₂.map g) := by
  induction l₁ with
  | nil => rfl
  | cons x l ih =>
    rw [List.product_cons, List.map_append, ih, List.map_cons, mul_cons, List.map_map,
      List.map_map]
    rfl

theorem map_mul (X : Mono S) (B C : Poly S) :
    mul (B.map (X ++ ·)) C = (mul B C).map (X ++ ·) := by
  induction B with
  | nil => rfl
  | cons Y B ih =>
    rw [List.map_cons, mul_cons, mul_cons, ih, List.map_append, List.map_map]
    simp [Function.comp_def]

theorem mul_assoc (A B C : Poly S) : mul (mul A B) C = mul A (mul B C) := by
  induction A with
  | nil => rfl
  | cons X A ih => rw [mul_cons, append_mul, map_mul, ih, mul_cons]

@[simp] theorem one_mul (A : Poly S) : mul [[]] A = A := by
  simp [mul_cons]

@[simp] theorem mul_one (A : Poly S) : mul A [[]] = A := by
  induction A with
  | nil => rfl
  | cons X A ih => simp [mul_cons, ih]

end Poly

/-! ### Lists of pairs -/

theorem map_prodMap_product {α β γ δ : Type*} (l₁ : List α) (l₂ : List β) (f : α → γ)
    (g : β → δ) : (l₁ ×ˢ l₂).map (Prod.map f g) = l₁.map f ×ˢ l₂.map g := by
  induction l₁ with
  | nil => rfl
  | cons x l ih =>
    rw [List.product_cons, List.map_append, ih, List.map_cons, List.product_cons, List.map_map,
      List.map_map]
    rfl

theorem map_finRange_getElem' {α : Type*} (l : List α) :
    (List.finRange l.length).map (fun i : Fin l.length => l[i]) = l :=
  List.ext_getElem (by simp) fun i _ _ => by simp

theorem append_product {α β : Type*} (l₁ l₂ : List α) (l : List β) :
    (l₁ ++ l₂) ×ˢ l = l₁ ×ˢ l ++ l₂ ×ˢ l := by
  induction l₁ with
  | nil => rfl
  | cons x l₁ ih => rw [List.cons_append, List.product_cons, List.product_cons, ih,
      List.append_assoc]

theorem product_assoc {α β γ : Type*} (l₁ : List α) (l₂ : List β) (l₃ : List γ) :
    ((l₁ ×ˢ l₂) ×ˢ l₃).map (Equiv.prodAssoc α β γ) = l₁ ×ˢ (l₂ ×ˢ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons x l₁ ih =>
    rw [List.product_cons, append_product, List.map_append, ih, List.product_cons]
    congr 1
    have : (l₂.map fun y => (x, y)) ×ˢ l₃ =
        (l₂ ×ˢ l₃).map (Prod.map (fun y => (x, y)) _root_.id) := by
      rw [map_prodMap_product, List.map_id]
    rw [this, List.map_map]
    rfl

theorem map_snd_product_finRange_one {β : Type*} (l : List β) :
    (List.finRange 1 ×ˢ l).map Prod.snd = l := by
  rw [show List.finRange 1 = [0] from rfl, List.product_cons, List.nil_product, List.append_nil,
    List.map_map]
  exact List.map_id _

theorem map_fst_product_finRange_one {α : Type*} (l : List α) :
    (l ×ˢ List.finRange 1).map Prod.fst = l := by
  induction l with
  | nil => rfl
  | cons x l ih => rw [List.product_cons, List.map_append, ih]; rfl

/-- Two maps, then three, along the same composite. -/
theorem map_map_eq₂₃ {α β γ δ ε : Type*} (l : List α) (f : α → β) (g : β → ε) (f' : α → γ)
    (g' : γ → δ) (h' : δ → ε) (H : ∀ x, g (f x) = h' (g' (f' x))) :
    (l.map f).map g = ((l.map f').map g').map h' := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => H x

/-- A list of pairs whose first components are in a sum, split into the two summands. -/
theorem map_sumProdDistrib_symm {α β γ : Type*} (l₁ : List α) (l₂ : List β) (l : List γ) :
    ((l₁ ×ˢ l).map Sum.inl ++ (l₂ ×ˢ l).map Sum.inr).map (Equiv.sumProdDistrib α β γ).symm =
      (l₁.map Sum.inl ++ l₂.map Sum.inr) ×ˢ l := by
  rw [List.map_append, append_product]
  congr 1
  · induction l₁ with
    | nil => rfl
    | cons x l₁ ih => simp [List.product_cons, ih, List.map_map, Function.comp_def]
  · induction l₂ with
    | nil => rfl
    | cons x l₂ ih => simp [List.product_cons, ih, List.map_map, Function.comp_def]

/-- One map, then three, along the same composite. -/
theorem map_eq_map₃ {α β γ ε : Type*} (l : List α) (f : α → ε) (g : α → β) (h : β → γ)
    (k : γ → ε) (H : ∀ x, f x = k (h (g x))) : l.map f = ((l.map g).map h).map k := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => H x

/-- Two maps, then two, along the same composite. -/
theorem map_map_eq₂₂ {α β γ δ : Type*} (l : List α) (f : α → β) (g : β → δ) (f' : α → γ)
    (g' : γ → δ) (H : ∀ x, g (f x) = g' (f' x)) : (l.map f).map g = (l.map f').map g' := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => H x

/-- One map, then two, along the same composite. -/
theorem map_eq_map₂ {α β γ : Type*} (l : List α) (f : α → γ) (g : α → β) (k : β → γ)
    (H : ∀ x, f x = k (g x)) : l.map f = (l.map g).map k := by
  simp only [List.map_map]
  exact List.map_congr_left fun x _ => H x

/-! ### Positions in a product -/

namespace Poly

/-- The pairs of a position of `A` and one of `C`, in lexicographic order. -/
abbrev pairs (A C : Poly S) : List (Fin A.length × Fin C.length) :=
  List.finRange A.length ×ˢ List.finRange C.length

theorem nodup_pairs (A C : Poly S) : (pairs A C).Nodup :=
  (List.nodup_finRange _).product (List.nodup_finRange _)

theorem mem_pairs (A C : Poly S) (p : Fin A.length × Fin C.length) : p ∈ pairs A C :=
  List.mem_product.2 ⟨List.mem_finRange _, List.mem_finRange _⟩

/-- The product, as the concatenations along the pairs of positions. -/
theorem map_pairs (A C : Poly S) : (pairs A C).map (fun p => A[p.1] ++ C[p.2]) = mul A C := by
  rw [map_product _ _ (fun x => A[x]) (fun z => C[z]), map_finRange_getElem',
    map_finRange_getElem']

theorem length_pairs (A C : Poly S) : (pairs A C).length = (mul A C).length := by
  rw [← map_pairs, List.length_map]

/-- The pair of positions of each position of the product. -/
def pairOf (A C : Poly S) (i : Fin (mul A C).length) : Fin A.length × Fin C.length :=
  (pairs A C)[(i : ℕ)]'(by rw [length_pairs]; exact i.isLt)

theorem bijective_pairOf (A C : Poly S) : Function.Bijective (pairOf A C) := by
  refine ⟨fun i j h => Fin.ext ((nodup_pairs A C).getElem_inj_iff.1 h), fun p => ?_⟩
  obtain ⟨i, hi, hp⟩ := List.mem_iff_getElem.1 (mem_pairs A C p)
  exact ⟨⟨i, length_pairs A C ▸ hi⟩, hp⟩

theorem getElem_mul (A C : Poly S) (i : Fin (mul A C).length) :
    (mul A C)[i] = A[(pairOf A C i).1] ++ C[(pairOf A C i).2] := by
  have := List.getElem_of_eq (map_pairs A C).symm (i := i) i.isLt
  rw [List.getElem_map] at this
  exact this

theorem map_finRange_pairOf (A C : Poly S) :
    (List.finRange (mul A C).length).map (pairOf A C) = pairs A C :=
  List.ext_getElem (by simp [length_pairs]) fun i _ _ => by simp [pairOf]

/-- The position in the product of a pair of positions. -/
noncomputable def posOf (A C : Poly S) : Fin A.length × Fin C.length → Fin (mul A C).length :=
  (Equiv.ofBijective _ (bijective_pairOf A C)).symm

@[simp] theorem pairOf_posOf (A C : Poly S) (p : Fin A.length × Fin C.length) :
    pairOf A C (posOf A C p) = p :=
  (Equiv.ofBijective _ (bijective_pairOf A C)).apply_symm_apply p

theorem bijective_posOf (A C : Poly S) : Function.Bijective (posOf A C) :=
  (Equiv.ofBijective _ (bijective_pairOf A C)).symm.bijective

theorem getElem_posOf (A C : Poly S) (p : Fin A.length × Fin C.length) :
    (mul A C)[posOf A C p] = A[p.1] ++ C[p.2] := by
  simp only [getElem_mul, pairOf_posOf]

theorem map_pairs_posOf (A C : Poly S) :
    (pairs A C).map (posOf A C) = List.finRange (mul A C).length := by
  rw [← map_finRange_pairOf, List.map_map]
  exact (List.map_congr_left fun i _ =>
    (Equiv.ofBijective _ (bijective_pairOf A C)).symm_apply_apply i).trans (List.map_id _)

end Poly

open Poly

/-! ### Adding a monomial on either side of a tape -/

namespace TapeOp

variable {T : Theory S Op}

/-- An operation on tapes with `Z` added on the left of every tape. -/
def monoLeft (Z : Mono S) : TapeOp T → TapeOp T
  | .branch X Y => .branch (Z ++ X) Y
  | .diagram (a := a) (b := b) f => .diagram (a := Z ++ a) (b := Z ++ b) (Boundary.of Z ◁ f)

/-- An operation on tapes with `Z` added on the right of every tape. -/
def monoRight (Z : Mono S) : TapeOp T → TapeOp T
  | .branch X Y => .branch X (Y ++ Z)
  | .diagram (a := a) (b := b) f => .diagram (a := a ++ Z) (b := b ++ Z) (f ▷ Boundary.of Z)

variable (bool : S)

theorem dom_monoLeft (Z : Mono S) (o : TapeOp T) :
    (monoLeft Z o).dom bool = (o.dom bool).map (Z ++ ·) := by
  cases o <;> simp [monoLeft, dom]

theorem cod_monoLeft (Z : Mono S) (o : TapeOp T) :
    (monoLeft Z o).cod = o.cod.map (Z ++ ·) := by
  cases o <;> simp [monoLeft, cod]

theorem dom_monoRight (Z : Mono S) (o : TapeOp T) :
    (monoRight Z o).dom bool = (o.dom bool).map (· ++ Z) := by
  cases o <;> simp [monoRight, dom]

theorem cod_monoRight (Z : Mono S) (o : TapeOp T) :
    (monoRight Z o).cod = o.cod.map (· ++ Z) := by
  cases o <;> simp [monoRight, cod]

/-- Two string diagrams are the same operation on tapes when they agree up to equalities of their
boundaries. -/
theorem diagram_congr {a a' b b' : Mono S} {f : Boundary.of (T := T) a ⟶ Boundary.of b}
    {f' : Boundary.of (T := T) a' ⟶ Boundary.of b'} (ha : a = a') (hb : b = b')
    (h : f ≫ eqToHom (congrArg Boundary.of hb) = eqToHom (congrArg Boundary.of ha) ≫ f') :
    diagram f = diagram f' := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h
  rw [h]

theorem monoLeft_nil (o : TapeOp T) : monoLeft [] o = o := by
  cases o with
  | branch X Y => rfl
  | @diagram a b f =>
    show diagram (Boundary.tensorHom (𝟙 (Boundary.of [])) f) = diagram f
    congr 1
    induction f using Boundary.hom_induction with
    | h F => exact Quotient.sound (OpenHypergraph.idNilTensor F).equiv

theorem monoRight_nil (o : TapeOp T) : monoRight [] o = o := by
  cases o with
  | branch X Y => simp [monoRight]
  | @diagram a b f =>
    refine diagram_congr (List.append_nil _) (List.append_nil _) ?_
    induction f using Boundary.hom_induction with
    | h F =>
      exact Boundary.homOf_comp_eqToHom_eq (F := OpenHypergraph.tensor F (OpenHypergraph.id []))
        (List.append_nil _) (List.append_nil _)
        ((OpenHypergraph.tensorIdNil F).cast rfl (List.append_nil _).symm).equiv

theorem monoLeft_append (X Y : Mono S) (o : TapeOp T) :
    monoLeft (X ++ Y) o = monoLeft X (monoLeft Y o) := by
  cases o with
  | branch X' Y' => simp [monoLeft]
  | @diagram a b f =>
    refine diagram_congr (List.append_assoc _ _ _) (List.append_assoc _ _ _) ?_
    calc _ = ((Boundary.of X ⊗ Boundary.of Y) ◁ f) ≫
          (α_ (Boundary.of X) (Boundary.of Y) (Boundary.of b)).hom := rfl
      _ = (α_ _ _ _).hom ≫ (Boundary.of X ◁ Boundary.of Y ◁ f) := by
          rw [tensor_whiskerLeft]; simp
      _ = _ := rfl

theorem monoRight_append (Y Z : Mono S) (o : TapeOp T) :
    monoRight (Y ++ Z) o = monoRight Z (monoRight Y o) := by
  cases o with
  | branch X' Y' => simp [monoRight]
  | @diagram a b f =>
    refine diagram_congr (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm ?_
    calc _ = (f ▷ (Boundary.of Y ⊗ Boundary.of Z)) ≫
          (α_ (Boundary.of b) (Boundary.of Y) (Boundary.of Z)).inv := rfl
      _ = (α_ _ _ _).inv ≫ (f ▷ Boundary.of Y ▷ Boundary.of Z) := by
          rw [whiskerRight_tensor]; simp
      _ = _ := rfl

theorem monoLeft_monoRight (X Y : Mono S) (o : TapeOp T) :
    monoLeft X (monoRight Y o) = monoRight Y (monoLeft X o) := by
  cases o with
  | branch X' Y' => rfl
  | @diagram a b f =>
    refine diagram_congr (List.append_assoc _ _ _).symm (List.append_assoc _ _ _).symm ?_
    calc _ = (Boundary.of X ◁ f ▷ Boundary.of Y) ≫
          (α_ (Boundary.of X) (Boundary.of b) (Boundary.of Y)).inv := rfl
      _ = (α_ _ _ _).inv ≫ ((Boundary.of X ◁ f) ▷ Boundary.of Y) := by
          rw [whisker_assoc]; simp
      _ = _ := rfl

end TapeOp

/-! ### Permuting the interfaces of open hypergraphs -/

namespace OpenHypergraph

section permute

variable {S' : Type} {Op' : Type*} {T' : Theory S' Op'} {a b a' b' : Mono S'}

theorem legL_tensor_appendL (F : OpenHypergraph T' a b) (F' : OpenHypergraph T' a' b')
    (j : Fin a.length) : (tensor F F').legL.fV (appendL a a' j) = .inl (F.legL.fV j) :=
  congrArg (fun m => m.fV j) (discreteInl_legL_tensor F F')

theorem legL_tensor_appendR (F : OpenHypergraph T' a b) (F' : OpenHypergraph T' a' b')
    (j : Fin a'.length) : (tensor F F').legL.fV (appendR a a' j) = .inr (F'.legL.fV j) :=
  congrArg (fun m => m.fV j) (discreteInr_legL_tensor F F')

/-- A position of `a ++ a'`, as one of `a` or one of `a'`. -/
noncomputable def splitFn (a a' : Mono S') : Fin (a ++ a').length → Fin a.length ⊕ Fin a'.length :=
  (Equiv.ofBijective _ (bijective_appendElim a a')).symm

@[simp] theorem splitFn_appendL (j : Fin a.length) : splitFn a a' (appendL a a' j) = .inl j :=
  (Equiv.ofBijective _ (bijective_appendElim a a')).symm_apply_apply (.inl j)

@[simp] theorem splitFn_appendR (j : Fin a'.length) : splitFn a a' (appendR a a' j) = .inr j :=
  (Equiv.ofBijective _ (bijective_appendElim a a')).symm_apply_apply (.inr j)

theorem bijective_splitFn (a a' : Mono S') : Function.Bijective (splitFn a a') :=
  (Equiv.ofBijective _ (bijective_appendElim a a')).symm.bijective

/-- A function whose open hypergraph is a permutation: its left leg is an isomorphism too. -/
theorem leftIso_ofFn {f : Fin a.length → Fin b.length} (hf : ∀ i, b[f i] = a[i])
    (hb : Function.Bijective f) : (ofFn (T := T') f hf).LeftIso :=
  ⟨⟨fun e => e.elim⟩, (List.nodup_finRange _).map hb.1,
    fun v => List.mem_map.2 (let ⟨i, hi⟩ := hb.2 v; ⟨i, List.mem_finRange i, hi⟩)⟩

/-- Permuting the outputs of `X` is permuting the inputs of `Y`, when a bijection of hypergraphs
matches the interfaces of `X` and `Y` along the permutations. -/
theorem compose_ofFn_equiv {X : OpenHypergraph T' a b} {Y : OpenHypergraph T' a' b'}
    (σ : Fin a.length → Fin a'.length) (hσ : ∀ i, a'[σ i] = a[i])
    (τ : Fin b.length → Fin b'.length) (hτ : ∀ i, b'[τ i] = b[i]) (hτb : Function.Bijective τ)
    (m : X.graph ⟶ Y.graph) (hV : Function.Bijective m.fV) (hE : Function.Bijective m.fE)
    (hin : ∀ i, m.fV (X.legL.fV i) = Y.legL.fV (σ i))
    (hout : ∀ j, m.fV (X.legR.fV j) = Y.legR.fV (τ j)) :
    compose X (ofFn τ hτ) ≈ compose (ofFn σ hσ) Y := by
  let e := Equiv.ofBijective τ hτb
  have hg : ((List.finRange b.length).map τ).map (X.legR.fV ∘ e.symm) = X.outputs := by
    rw [List.map_map, ← map_finRange_legR X]
    exact List.map_congr_left fun j _ => congrArg X.legR.fV (e.symm_apply_apply j)
  refine Setoid.trans (composeLeftIsoIso X (ofFn τ hτ) (leftIso_ofFn hτ hτb) _ hg).equiv
    (Setoid.trans ?_ (Setoid.symm (composeRightIsoIso (ofFn σ hσ) Y (rightIso_ofFn σ hσ)
      Y.legL.fV (map_finRange_legL Y)).equiv))
  refine equiv_of_bijective m hV hE ?_ ?_
  · show X.inputs.map m.fV = ((List.finRange a.length).map σ).map Y.legL.fV
    rw [← map_finRange_legL X, List.map_map, List.map_map]
    exact List.map_congr_left fun i _ => hin i
  · show ((List.finRange b'.length).map (X.legR.fV ∘ e.symm)).map m.fV = Y.outputs
    rw [← map_finRange_legR Y, List.map_map]
    refine List.map_congr_left fun j _ => ?_
    show m.fV (X.legR.fV (e.symm j)) = Y.legR.fV j
    rw [hout]
    exact congrArg Y.legR.fV (e.apply_symm_apply j)

end permute

end OpenHypergraph

namespace Tape

variable {T : Theory S Op} {bool : S}

/-! ### Whiskering open hypergraphs of tapes -/

/-- Adding `Z` on the left of every tape: a morphism of the theory of tapes. -/
def monoLeft (Z : Mono S) : Theory.Hom (tapeTheory T bool) (tapeTheory T bool) where
  sort := (Z ++ ·)
  op := TapeOp.monoLeft Z
  dom_op := TapeOp.dom_monoLeft bool Z
  cod_op := TapeOp.cod_monoLeft Z

/-- Adding `Z` on the right of every tape: a morphism of the theory of tapes. -/
def monoRight (Z : Mono S) : Theory.Hom (tapeTheory T bool) (tapeTheory T bool) where
  sort := (· ++ Z)
  op := TapeOp.monoRight Z
  dom_op := TapeOp.dom_monoRight bool Z
  cod_op := TapeOp.cod_monoRight Z

section whisker

variable (A C : Poly S)

/-- A copy of `G` for each monomial of `A`, with that monomial added on the left of every tape
of the copy. -/
def leftMulGraph (G : Hypergraph (tapeTheory T bool)) : Hypergraph (tapeTheory T bool) where
  V := Fin A.length × G.V
  E := Fin A.length × G.E
  vlabel p := A[p.1] ++ G.vlabel p.2
  elabel p := TapeOp.monoLeft A[p.1] (G.elabel p.2)
  src p := (G.src p.2).map (Prod.mk p.1)
  tgt p := (G.tgt p.2).map (Prod.mk p.1)
  src_typed p := by
    rw [List.map_map]
    show _ = TapeOp.dom bool (TapeOp.monoLeft _ _)
    rw [TapeOp.dom_monoLeft, show TapeOp.dom bool (G.elabel p.2) = (G.src p.2).map G.vlabel from
      (G.src_typed p.2).symm, List.map_map]
    rfl
  tgt_typed p := by
    rw [List.map_map]
    show _ = TapeOp.cod (TapeOp.monoLeft _ _)
    rw [TapeOp.cod_monoLeft, show TapeOp.cod (G.elabel p.2) = (G.tgt p.2).map G.vlabel from
      (G.tgt_typed p.2).symm, List.map_map]
    rfl

/-- A copy of `G` for each monomial of `C`, with that monomial added on the right of every tape
of the copy. -/
def rightMulGraph (G : Hypergraph (tapeTheory T bool)) : Hypergraph (tapeTheory T bool) where
  V := G.V × Fin C.length
  E := G.E × Fin C.length
  vlabel p := G.vlabel p.1 ++ C[p.2]
  elabel p := TapeOp.monoRight C[p.2] (G.elabel p.1)
  src p := (G.src p.1).map (·, p.2)
  tgt p := (G.tgt p.1).map (·, p.2)
  src_typed p := by
    rw [List.map_map]
    show _ = TapeOp.dom bool (TapeOp.monoRight _ _)
    rw [TapeOp.dom_monoRight, show TapeOp.dom bool (G.elabel p.1) = (G.src p.1).map G.vlabel from
      (G.src_typed p.1).symm, List.map_map]
    rfl
  tgt_typed p := by
    rw [List.map_map]
    show _ = TapeOp.cod (TapeOp.monoRight _ _)
    rw [TapeOp.cod_monoRight, show TapeOp.cod (G.elabel p.1) = (G.tgt p.1).map G.vlabel from
      (G.tgt_typed p.1).symm, List.map_map]
    rfl

variable {a b c : Poly S}

/-- `A ◁ F`: a copy of `F` for each monomial `X` of `A`, with `X` added on the left of every
tape. Its interfaces are those of `F`, once for each monomial of `A`, in lexicographic order. -/
def leftMul (F : OpenHypergraph (tapeTheory T bool) a b) :
    OpenHypergraph (tapeTheory T bool) (mul A a) (mul A b) where
  graph := leftMulGraph A F.graph
  inputs := List.finRange A.length ×ˢ F.inputs
  outputs := List.finRange A.length ×ˢ F.outputs
  inputs_typed := (map_product _ _ (fun x => A[x]) F.graph.vlabel).trans
    (by rw [F.inputs_typed, map_finRange_getElem'])
  outputs_typed := (map_product _ _ (fun x => A[x]) F.graph.vlabel).trans
    (by rw [F.outputs_typed, map_finRange_getElem'])

/-- `F ▷ C`: a copy of `F` for each monomial `Z` of `C`, with `Z` added on the right of every
tape. Its interfaces are those of `F`, each followed by every monomial of `C`. -/
def rightMul (F : OpenHypergraph (tapeTheory T bool) a b) :
    OpenHypergraph (tapeTheory T bool) (mul a C) (mul b C) where
  graph := rightMulGraph C F.graph
  inputs := F.inputs ×ˢ List.finRange C.length
  outputs := F.outputs ×ˢ List.finRange C.length
  inputs_typed := (map_product _ _ F.graph.vlabel (fun z => C[z])).trans
    (by rw [F.inputs_typed, map_finRange_getElem'])
  outputs_typed := (map_product _ _ F.graph.vlabel (fun z => C[z])).trans
    (by rw [F.outputs_typed, map_finRange_getElem'])

/-! ### Degrees and acyclicity -/

theorem outDegree_leftMulGraph (G : Hypergraph (tapeTheory T bool)) (x : Fin A.length)
    (v : G.V) : (leftMulGraph A G).outDegree (x, v) = G.outDegree v :=
  degree_map (l := G.src) (l' := (leftMulGraph A G).src) (Prod.mk x) (Prod.mk x)
    (fun _ h => (Prod.mk.inj h).2) (fun _ _ h => (Prod.mk.inj h).2) (fun _ => rfl) (by
      rintro ⟨x', e⟩ h
      obtain ⟨u, -, hu⟩ := List.mem_map.1 h
      obtain ⟨rfl, -⟩ := Prod.mk.inj hu
      exact ⟨e, rfl⟩)

theorem outDegree_rightMulGraph (G : Hypergraph (tapeTheory T bool)) (z : Fin C.length)
    (v : G.V) : (rightMulGraph C G).outDegree (v, z) = G.outDegree v :=
  degree_map (l := G.src) (l' := (rightMulGraph C G).src) (·, z) (·, z)
    (fun _ h => (Prod.mk.inj h).1) (fun _ _ h => (Prod.mk.inj h).1) (fun _ => rfl) (by
      rintro ⟨e, z'⟩ h
      obtain ⟨u, -, hu⟩ := List.mem_map.1 h
      obtain ⟨-, rfl⟩ := Prod.mk.inj hu
      exact ⟨e, rfl⟩)

theorem acyclic_leftMulGraph {G : Hypergraph (tapeTheory T bool)} (h : G.Acyclic) :
    (leftMulGraph A G).Acyclic := fun p hp =>
  h p.2 (Relation.TransGen.lift Prod.snd (fun _ _ ⟨e, hu, hw⟩ => ⟨e.2,
    by obtain ⟨_, h', rfl⟩ := List.mem_map.1 hu; exact h',
    by obtain ⟨_, h', rfl⟩ := List.mem_map.1 hw; exact h'⟩) _ _ hp)

theorem acyclic_rightMulGraph {G : Hypergraph (tapeTheory T bool)} (h : G.Acyclic) :
    (rightMulGraph C G).Acyclic := fun p hp =>
  h p.1 (Relation.TransGen.lift Prod.fst (fun _ _ ⟨e, hu, hw⟩ => ⟨e.1,
    by obtain ⟨_, h', rfl⟩ := List.mem_map.1 hu; exact h',
    by obtain ⟨_, h', rfl⟩ := List.mem_map.1 hw; exact h'⟩) _ _ hp)

variable {A C} {F : OpenHypergraph (tapeTheory T bool) a b}

theorem RightMonogamous.leftMul (h : F.RightMonogamous) : (leftMul A F).RightMonogamous where
  nodup := (List.nodup_finRange _).product h.nodup
  outDegree_of_mem := by
    rintro ⟨x, v⟩ hv
    exact (outDegree_leftMulGraph A F.graph x v).trans
      (h.outDegree_of_mem v (List.mem_product.1 hv).2)
  outDegree_of_not_mem := by
    rintro ⟨x, v⟩ hv
    exact (outDegree_leftMulGraph A F.graph x v).trans (h.outDegree_of_not_mem v
      fun h' => hv (List.mem_product.2 ⟨List.mem_finRange x, h'⟩))

theorem RightMonogamous.rightMul (h : F.RightMonogamous) : (rightMul C F).RightMonogamous where
  nodup := h.nodup.product (List.nodup_finRange _)
  outDegree_of_mem := by
    rintro ⟨v, z⟩ hv
    exact (outDegree_rightMulGraph C F.graph z v).trans
      (h.outDegree_of_mem v (List.mem_product.1 hv).1)
  outDegree_of_not_mem := by
    rintro ⟨v, z⟩ hv
    exact (outDegree_rightMulGraph C F.graph z v).trans (h.outDegree_of_not_mem v
      fun h' => hv (List.mem_product.2 ⟨h', List.mem_finRange z⟩))

theorem Acyclic.leftMul (h : F.Acyclic) : (leftMul A F).Acyclic := acyclic_leftMulGraph A h

theorem Acyclic.rightMul (h : F.Acyclic) : (rightMul C F).Acyclic := acyclic_rightMulGraph C h

/-! ### Whiskering respects isomorphism -/

theorem bijective_fV {G H : Hypergraph (tapeTheory T bool)} (e : G ≅ H) :
    Function.Bijective e.hom.fV :=
  ⟨fV_injective e, fun w => ⟨e.inv.fV w, by rw [← comp_fV, e.inv_hom_id, id_fV]⟩⟩

theorem bijective_fE {G H : Hypergraph (tapeTheory T bool)} (e : G ≅ H) :
    Function.Bijective e.hom.fE :=
  ⟨fE_injective e, fE_surjective e⟩

variable (A C)

theorem leftMul_congr {G : OpenHypergraph (tapeTheory T bool) a b} (h : F ≈ G) :
    leftMul A F ≈ leftMul A G := by
  obtain ⟨e⟩ := h
  refine OpenHypergraph.equiv_of_bijective
    { fV := Prod.map _root_.id e.iso.hom.fV
      fE := Prod.map _root_.id e.iso.hom.fE
      vlabel_fV := fun p => congrArg (A[p.1] ++ ·) (e.iso.hom.vlabel_fV p.2)
      elabel_fE := fun p => congrArg (TapeOp.monoLeft A[p.1]) (e.iso.hom.elabel_fE p.2)
      src_fE := fun p => by
        show (G.graph.src (e.iso.hom.fE p.2)).map (Prod.mk p.1) =
          ((F.graph.src p.2).map (Prod.mk p.1)).map (Prod.map _root_.id e.iso.hom.fV)
        rw [e.iso.hom.src_fE, List.map_map, List.map_map]
        rfl
      tgt_fE := fun p => by
        show (G.graph.tgt (e.iso.hom.fE p.2)).map (Prod.mk p.1) =
          ((F.graph.tgt p.2).map (Prod.mk p.1)).map (Prod.map _root_.id e.iso.hom.fV)
        rw [e.iso.hom.tgt_fE, List.map_map, List.map_map]
        rfl }
    (Function.bijective_id.prodMap (bijective_fV e.iso))
    (Function.bijective_id.prodMap (bijective_fE e.iso)) ?_ ?_
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id, e.inputs_eq]; rfl)
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id, e.outputs_eq]; rfl)

theorem rightMul_congr {G : OpenHypergraph (tapeTheory T bool) a b} (h : F ≈ G) :
    rightMul C F ≈ rightMul C G := by
  obtain ⟨e⟩ := h
  refine OpenHypergraph.equiv_of_bijective
    { fV := Prod.map e.iso.hom.fV _root_.id
      fE := Prod.map e.iso.hom.fE _root_.id
      vlabel_fV := fun p => congrArg (· ++ C[p.2]) (e.iso.hom.vlabel_fV p.1)
      elabel_fE := fun p => congrArg (TapeOp.monoRight C[p.2]) (e.iso.hom.elabel_fE p.1)
      src_fE := fun p => by
        show (G.graph.src (e.iso.hom.fE p.1)).map (·, p.2) =
          ((F.graph.src p.1).map (·, p.2)).map (Prod.map e.iso.hom.fV _root_.id)
        rw [e.iso.hom.src_fE, List.map_map, List.map_map]
        rfl
      tgt_fE := fun p => by
        show (G.graph.tgt (e.iso.hom.fE p.1)).map (·, p.2) =
          ((F.graph.tgt p.1).map (·, p.2)).map (Prod.map e.iso.hom.fV _root_.id)
        rw [e.iso.hom.tgt_fE, List.map_map, List.map_map]
        rfl }
    ((bijective_fV e.iso).prodMap Function.bijective_id)
    ((bijective_fE e.iso).prodMap Function.bijective_id) ?_ ?_
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id, e.inputs_eq]; rfl)
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id, e.outputs_eq]; rfl)

/-! ### Whiskering morphisms of hypergraphs -/

section maps

variable (A C : Poly S) {G H : Hypergraph (tapeTheory T bool)}

/-- Whiskering a morphism of hypergraphs on the left. -/
def leftMulMap (f : G ⟶ H) : leftMulGraph A G ⟶ leftMulGraph A H where
  fV := Prod.map _root_.id f.fV
  fE := Prod.map _root_.id f.fE
  vlabel_fV p := congrArg (A[p.1] ++ ·) (f.vlabel_fV p.2)
  elabel_fE p := congrArg (TapeOp.monoLeft A[p.1]) (f.elabel_fE p.2)
  src_fE p := by
    show (H.src (f.fE p.2)).map (Prod.mk p.1) =
      ((G.src p.2).map (Prod.mk p.1)).map (Prod.map _root_.id f.fV)
    rw [f.src_fE, List.map_map, List.map_map]
    rfl
  tgt_fE p := by
    show (H.tgt (f.fE p.2)).map (Prod.mk p.1) =
      ((G.tgt p.2).map (Prod.mk p.1)).map (Prod.map _root_.id f.fV)
    rw [f.tgt_fE, List.map_map, List.map_map]
    rfl

/-- Whiskering a morphism of hypergraphs on the right. -/
def rightMulMap (f : G ⟶ H) : rightMulGraph C G ⟶ rightMulGraph C H where
  fV := Prod.map f.fV _root_.id
  fE := Prod.map f.fE _root_.id
  vlabel_fV p := congrArg (· ++ C[p.2]) (f.vlabel_fV p.1)
  elabel_fE p := congrArg (TapeOp.monoRight C[p.2]) (f.elabel_fE p.1)
  src_fE p := by
    show (H.src (f.fE p.1)).map (·, p.2) =
      ((G.src p.1).map (·, p.2)).map (Prod.map f.fV _root_.id)
    rw [f.src_fE, List.map_map, List.map_map]
    rfl
  tgt_fE p := by
    show (H.tgt (f.fE p.1)).map (·, p.2) =
      ((G.tgt p.1).map (·, p.2)).map (Prod.map f.fV _root_.id)
    rw [f.tgt_fE, List.map_map, List.map_map]
    rfl

end maps

/-! ### The legs of whiskerings -/

section legs

variable (A C : Poly S) {a b c : Poly S} (F : OpenHypergraph (tapeTheory T bool) a b)

theorem legL_leftMul (i : Fin (mul A a).length) :
    (leftMul A F).legL.fV i = ((pairOf A a i).1, F.legL.fV (pairOf A a i).2) := by
  have h : (leftMul A F).inputs = (pairs A a).map (Prod.map _root_.id F.legL.fV) := by
    rw [map_prodMap_product, List.map_id, OpenHypergraph.map_finRange_legL]
    rfl
  have := List.getElem_of_eq h (i := i) (by rw [OpenHypergraph.length_inputs]; exact i.isLt)
  exact this.trans (List.getElem_map _)

theorem legR_leftMul (i : Fin (mul A b).length) :
    (leftMul A F).legR.fV i = ((pairOf A b i).1, F.legR.fV (pairOf A b i).2) := by
  have h : (leftMul A F).outputs = (pairs A b).map (Prod.map _root_.id F.legR.fV) := by
    rw [map_prodMap_product, List.map_id, OpenHypergraph.map_finRange_legR]
    rfl
  have := List.getElem_of_eq h (i := i) (by rw [OpenHypergraph.length_outputs]; exact i.isLt)
  exact this.trans (List.getElem_map _)

theorem legL_rightMul (i : Fin (mul a C).length) :
    (rightMul C F).legL.fV i = (F.legL.fV (pairOf a C i).1, (pairOf a C i).2) := by
  have h : (rightMul C F).inputs = (pairs a C).map (Prod.map F.legL.fV _root_.id) := by
    rw [map_prodMap_product, List.map_id, OpenHypergraph.map_finRange_legL]
    rfl
  have := List.getElem_of_eq h (i := i) (by rw [OpenHypergraph.length_inputs]; exact i.isLt)
  exact this.trans (List.getElem_map _)

theorem legR_rightMul (i : Fin (mul b C).length) :
    (rightMul C F).legR.fV i = (F.legR.fV (pairOf b C i).1, (pairOf b C i).2) := by
  have h : (rightMul C F).outputs = (pairs b C).map (Prod.map F.legR.fV _root_.id) := by
    rw [map_prodMap_product, List.map_id, OpenHypergraph.map_finRange_legR]
    rfl
  have := List.getElem_of_eq h (i := i) (by rw [OpenHypergraph.length_outputs]; exact i.isLt)
  exact this.trans (List.getElem_map _)

end legs

/-! ### Whiskering preserves identities and composition -/

section functor

open OpenHypergraph

variable (A C : Poly S) {a b c : Poly S}

theorem leftMul_id (a : Poly S) :
    leftMul A (OpenHypergraph.id (T := tapeTheory T bool) a) ≈ OpenHypergraph.id (mul A a) :=
  Setoid.symm (equiv_of_bijective
    { fV := pairOf A a
      fE := fun e => e.elim
      vlabel_fV := fun i => (getElem_mul A a i).symm
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    (bijective_pairOf A a) ⟨fun e => e.elim, fun p => p.2.elim⟩
    (map_finRange_pairOf A a) (map_finRange_pairOf A a))

theorem rightMul_id (a : Poly S) :
    rightMul C (OpenHypergraph.id (T := tapeTheory T bool) a) ≈ OpenHypergraph.id (mul a C) :=
  Setoid.symm (equiv_of_bijective
    { fV := pairOf a C
      fE := fun e => e.elim
      vlabel_fV := fun i => (getElem_mul a C i).symm
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    (bijective_pairOf a C) ⟨fun e => e.elim, fun p => p.1.elim⟩
    (map_finRange_pairOf a C) (map_finRange_pairOf a C))

variable {F : OpenHypergraph (tapeTheory T bool) a b} {G : OpenHypergraph (tapeTheory T bool) b c}

theorem leftMul_compose (hF : F.outputs.Nodup) :
    compose (leftMul A F) (leftMul A G) ≈ leftMul A (compose F G) := by
  have hnot : ∀ x v, (x, v) ∉ (leftMul A F).outputs → v ∉ F.outputs := fun x _ hv h =>
    hv (List.mem_product.2 ⟨List.mem_finRange x, h⟩)
  refine compose_equiv_of_cover (leftMulMap A (pushoutInl F.legR G.legL))
    (leftMulMap A (pushoutInr F.legR G.legL)) (fun i => ?_)
    (Function.injective_id.prodMap (pushoutInr_injective hF)) ?_ ?_ ?_
    (Function.injective_id.prodMap pushoutInl_fE_injective)
    (Function.injective_id.prodMap pushoutInr_fE_injective) ?_ ?_ ?_ ?_
  · rw [legR_leftMul, legL_leftMul]
    exact Prod.ext rfl
      (congrArg (fun m => m.fV (pairOf A b i).2) (pushout_condition F.legR G.legL))
  · rintro ⟨x, v⟩ hv ⟨y, u⟩ h
    exact Prod.ext (Prod.ext_iff.1 h).1 (pushoutInl_eq hF (hnot x v hv) (Prod.ext_iff.1 h).2)
  · rintro ⟨x, v⟩ hv ⟨y, w⟩ h
    exact pushoutInl_ne_pushoutInr hF (hnot x v hv) w (Prod.ext_iff.1 h).2
  · rintro ⟨x, q⟩
    rcases vertex_cases q with ⟨v, -, rfl⟩ | ⟨w, rfl⟩
    · exact .inl ⟨(x, v), rfl⟩
    · exact .inr ⟨(x, w), rfl⟩
  · rintro ⟨x, e⟩ ⟨y, e'⟩ h
    have := congrArg normalE (Prod.ext_iff.1 h).2
    cases this
  · rintro ⟨x, q⟩
    rcases edge_cases q with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact .inl ⟨(x, e), rfl⟩
    · exact .inr ⟨(x, e), rfl⟩
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id]; rfl)
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id]; rfl)

theorem rightMul_compose (hF : F.outputs.Nodup) :
    compose (rightMul C F) (rightMul C G) ≈ rightMul C (compose F G) := by
  have hnot : ∀ v z, (v, z) ∉ (rightMul C F).outputs → v ∉ F.outputs := fun _ z hv h =>
    hv (List.mem_product.2 ⟨h, List.mem_finRange z⟩)
  refine compose_equiv_of_cover (rightMulMap C (pushoutInl F.legR G.legL))
    (rightMulMap C (pushoutInr F.legR G.legL)) (fun i => ?_)
    ((pushoutInr_injective hF).prodMap Function.injective_id) ?_ ?_ ?_
    (pushoutInl_fE_injective.prodMap Function.injective_id)
    (pushoutInr_fE_injective.prodMap Function.injective_id) ?_ ?_ ?_ ?_
  · rw [legR_rightMul, legL_rightMul]
    exact Prod.ext
      (congrArg (fun m => m.fV (pairOf b C i).1) (pushout_condition F.legR G.legL)) rfl
  · rintro ⟨v, z⟩ hv ⟨u, y⟩ h
    exact Prod.ext (pushoutInl_eq hF (hnot v z hv) (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  · rintro ⟨v, z⟩ hv ⟨w, y⟩ h
    exact pushoutInl_ne_pushoutInr hF (hnot v z hv) w (Prod.ext_iff.1 h).1
  · rintro ⟨q, z⟩
    rcases vertex_cases q with ⟨v, -, rfl⟩ | ⟨w, rfl⟩
    · exact .inl ⟨(v, z), rfl⟩
    · exact .inr ⟨(w, z), rfl⟩
  · rintro ⟨e, x⟩ ⟨e', y⟩ h
    have := congrArg normalE (Prod.ext_iff.1 h).1
    cases this
  · rintro ⟨q, z⟩
    rcases edge_cases q with ⟨e, rfl⟩ | ⟨e, rfl⟩
    · exact .inl ⟨(e, z), rfl⟩
    · exact .inr ⟨(e, z), rfl⟩
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id]; rfl)
  · exact (map_prodMap_product _ _ _ _).trans (by rw [List.map_id]; rfl)

end functor

/-! ### Units, associativity and sums -/

section laws

open OpenHypergraph

variable {a b : Poly S} (F : OpenHypergraph (tapeTheory T bool) a b)

theorem leftMul_one : (leftMul [[]] F).cast (one_mul a) (one_mul b) ≈ F :=
  equiv_of_bijective
    { fV := Prod.snd
      fE := Prod.snd
      vlabel_fV := fun p => by
        show _ = [[]][p.1] ++ _
        simp
      elabel_fE := fun p => by
        show _ = TapeOp.monoLeft [[]][p.1] _
        simp [TapeOp.monoLeft_nil]
      src_fE := fun p => by
        show _ = ((F.graph.src p.2).map (Prod.mk p.1)).map Prod.snd
        rw [List.map_map]
        exact (List.map_id _).symm
      tgt_fE := fun p => by
        show _ = ((F.graph.tgt p.2).map (Prod.mk p.1)).map Prod.snd
        rw [List.map_map]
        exact (List.map_id _).symm }
    ⟨fun _ _ h => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) h,
      fun v => ⟨(⟨0, by simp⟩, v), rfl⟩⟩
    ⟨fun _ _ h => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) h,
      fun e => ⟨(⟨0, by simp⟩, e), rfl⟩⟩
    (map_snd_product_finRange_one _) (map_snd_product_finRange_one _)

theorem rightMul_one : (rightMul [[]] F).cast (mul_one a) (mul_one b) ≈ F :=
  equiv_of_bijective
    { fV := Prod.fst
      fE := Prod.fst
      vlabel_fV := fun p => by
        show _ = _ ++ [[]][p.2]
        simp
      elabel_fE := fun p => by
        show _ = TapeOp.monoRight [[]][p.2] _
        simp [TapeOp.monoRight_nil]
      src_fE := fun p => by
        show _ = ((F.graph.src p.1).map (·, p.2)).map Prod.fst
        rw [List.map_map]
        exact (List.map_id _).symm
      tgt_fE := fun p => by
        show _ = ((F.graph.tgt p.1).map (·, p.2)).map Prod.fst
        rw [List.map_map]
        exact (List.map_id _).symm }
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim (α := Fin 1) _ _),
      fun v => ⟨(v, ⟨0, by simp⟩), rfl⟩⟩
    ⟨fun _ _ h => Prod.ext h (Subsingleton.elim (α := Fin 1) _ _),
      fun e => ⟨(e, ⟨0, by simp⟩), rfl⟩⟩
    (map_fst_product_finRange_one _) (map_fst_product_finRange_one _)

variable (A A' B C : Poly S)

theorem leftMul_leftMul :
    (leftMul A (leftMul B F)).cast (mul_assoc A B a).symm (mul_assoc A B b).symm ≈
      leftMul (mul A B) F :=
  equiv_of_bijective
    { fV := Prod.map (posOf A B) _root_.id ∘ (Equiv.prodAssoc _ _ _).symm
      fE := Prod.map (posOf A B) _root_.id ∘ (Equiv.prodAssoc _ _ _).symm
      vlabel_fV := fun p => by
        show (mul A B)[posOf A B (p.1, p.2.1)] ++ _ = A[p.1] ++ (B[p.2.1] ++ _)
        rw [getElem_posOf, List.append_assoc]
        rfl
      elabel_fE := fun p => by
        show TapeOp.monoLeft (mul A B)[posOf A B (p.1, p.2.1)] _ =
          TapeOp.monoLeft A[p.1] (TapeOp.monoLeft B[p.2.1] _)
        rw [getElem_posOf, TapeOp.monoLeft_append]
        rfl
      src_fE := fun p => map_eq_map₃ _ _ _ _ _ (by intro _; rfl)
      tgt_fE := fun p => map_eq_map₃ _ _ _ _ _ (by intro _; rfl) }
    (((bijective_posOf A B).prodMap Function.bijective_id).comp
      (Equiv.prodAssoc _ _ _).symm.bijective)
    (((bijective_posOf A B).prodMap Function.bijective_id).comp
      (Equiv.prodAssoc _ _ _).symm.bijective)
    (by
      show (List.finRange A.length ×ˢ (List.finRange B.length ×ˢ F.inputs)).map
        (Prod.map (posOf A B) _root_.id ∘ (Equiv.prodAssoc _ _ _).symm) =
          List.finRange (mul A B).length ×ˢ F.inputs
      rw [← List.map_map, ← product_assoc, List.map_map (g := (Equiv.prodAssoc _ _ _).symm),
        Equiv.symm_comp_self, List.map_id, map_prodMap_product, map_pairs_posOf, List.map_id])
    (by
      show (List.finRange A.length ×ˢ (List.finRange B.length ×ˢ F.outputs)).map
        (Prod.map (posOf A B) _root_.id ∘ (Equiv.prodAssoc _ _ _).symm) =
          List.finRange (mul A B).length ×ˢ F.outputs
      rw [← List.map_map, ← product_assoc, List.map_map (g := (Equiv.prodAssoc _ _ _).symm),
        Equiv.symm_comp_self, List.map_id, map_prodMap_product, map_pairs_posOf, List.map_id])

theorem rightMul_rightMul :
    (rightMul C (rightMul B F)).cast (mul_assoc a B C) (mul_assoc b B C) ≈
      rightMul (mul B C) F :=
  equiv_of_bijective
    { fV := Prod.map _root_.id (posOf B C) ∘ Equiv.prodAssoc _ _ _
      fE := Prod.map _root_.id (posOf B C) ∘ Equiv.prodAssoc _ _ _
      vlabel_fV := fun p => by
        show _ ++ (mul B C)[posOf B C (p.1.2, p.2)] = (_ ++ B[p.1.2]) ++ C[p.2]
        rw [getElem_posOf, List.append_assoc]
        rfl
      elabel_fE := fun p => by
        show TapeOp.monoRight (mul B C)[posOf B C (p.1.2, p.2)] _ =
          TapeOp.monoRight C[p.2] (TapeOp.monoRight B[p.1.2] _)
        rw [getElem_posOf, TapeOp.monoRight_append]
        rfl
      src_fE := fun p => map_eq_map₃ _ _ _ _ _ (by intro _; rfl)
      tgt_fE := fun p => map_eq_map₃ _ _ _ _ _ (by intro _; rfl) }
    ((Function.bijective_id.prodMap (bijective_posOf B C)).comp
      (Equiv.prodAssoc _ _ _).bijective)
    ((Function.bijective_id.prodMap (bijective_posOf B C)).comp
      (Equiv.prodAssoc _ _ _).bijective)
    (by
      show ((F.inputs ×ˢ List.finRange B.length) ×ˢ List.finRange C.length).map
        (Prod.map _root_.id (posOf B C) ∘ Equiv.prodAssoc _ _ _) =
          F.inputs ×ˢ List.finRange (mul B C).length
      rw [← List.map_map, product_assoc, map_prodMap_product, map_pairs_posOf, List.map_id])
    (by
      show ((F.outputs ×ˢ List.finRange B.length) ×ˢ List.finRange C.length).map
        (Prod.map _root_.id (posOf B C) ∘ Equiv.prodAssoc _ _ _) =
          F.outputs ×ˢ List.finRange (mul B C).length
      rw [← List.map_map, product_assoc, map_prodMap_product, map_pairs_posOf, List.map_id])

theorem rightMul_leftMul :
    (rightMul C (leftMul A F)).cast (mul_assoc A a C) (mul_assoc A b C) ≈
      leftMul A (rightMul C F) :=
  equiv_of_bijective
    { fV := Equiv.prodAssoc _ _ _
      fE := Equiv.prodAssoc _ _ _
      vlabel_fV := fun p => (List.append_assoc _ _ _).symm
      elabel_fE := fun p => TapeOp.monoLeft_monoRight _ _ _
      src_fE := fun p => map_map_eq₂₃ _ _ _ _ _ _ (by intro _; rfl)
      tgt_fE := fun p => map_map_eq₂₃ _ _ _ _ _ _ (by intro _; rfl) }
    (Equiv.bijective _) (Equiv.bijective _) (product_assoc _ _ _) (product_assoc _ _ _)

theorem tensor_leftMul :
    tensor (leftMul A F) (leftMul A' F) ≈
      (leftMul (A ++ A') F).cast (append_mul A A' a) (append_mul A A' b) := by
  refine equiv_of_bijective
    { fV := Prod.map (Sum.elim (appendL A A') (appendR A A')) _root_.id ∘
        (Equiv.sumProdDistrib _ _ _).symm
      fE := Prod.map (Sum.elim (appendL A A') (appendR A A')) _root_.id ∘
        (Equiv.sumProdDistrib _ _ _).symm
      vlabel_fV := ?_
      elabel_fE := ?_
      src_fE := ?_
      tgt_fE := ?_ }
    (((OpenHypergraph.bijective_appendElim A A').prodMap Function.bijective_id).comp
      (Equiv.sumProdDistrib _ _ _).symm.bijective)
    (((OpenHypergraph.bijective_appendElim A A').prodMap Function.bijective_id).comp
      (Equiv.sumProdDistrib _ _ _).symm.bijective) ?_ ?_
  · rintro (⟨x, v⟩ | ⟨x, v⟩)
    · show (A ++ A')[appendL A A' x] ++ _ = A[x] ++ _
      rw [OpenHypergraph.getElem_appendL]
      rfl
    · show (A ++ A')[appendR A A' x] ++ _ = A'[x] ++ _
      rw [OpenHypergraph.getElem_appendR]
      rfl
  · rintro (⟨x, e⟩ | ⟨x, e⟩)
    · show TapeOp.monoLeft (A ++ A')[appendL A A' x] _ = TapeOp.monoLeft A[x] _
      rw [OpenHypergraph.getElem_appendL]
      rfl
    · show TapeOp.monoLeft (A ++ A')[appendR A A' x] _ = TapeOp.monoLeft A'[x] _
      rw [OpenHypergraph.getElem_appendR]
      rfl
  · rintro (⟨x, e⟩ | ⟨x, e⟩) <;> exact map_eq_map₃ _ _ _ _ _ (by intro _; rfl)
  · rintro (⟨x, e⟩ | ⟨x, e⟩) <;> exact map_eq_map₃ _ _ _ _ _ (by intro _; rfl)
  · show ((List.finRange A.length ×ˢ F.inputs).map Sum.inl ++
        (List.finRange A'.length ×ˢ F.inputs).map Sum.inr).map
        (Prod.map (Sum.elim (appendL A A') (appendR A A')) _root_.id ∘
          (Equiv.sumProdDistrib _ _ _).symm) = List.finRange (A ++ A').length ×ˢ F.inputs
    rw [← List.map_map, map_sumProdDistrib_symm, map_prodMap_product, List.map_id,
      List.map_append, List.map_map, List.map_map, finRange_append]
    rfl
  · show ((List.finRange A.length ×ˢ F.outputs).map Sum.inl ++
        (List.finRange A'.length ×ˢ F.outputs).map Sum.inr).map
        (Prod.map (Sum.elim (appendL A A') (appendR A A')) _root_.id ∘
          (Equiv.sumProdDistrib _ _ _).symm) = List.finRange (A ++ A').length ×ˢ F.outputs
    rw [← List.map_map, map_sumProdDistrib_symm, map_prodMap_product, List.map_id,
      List.map_append, List.map_map, List.map_map, finRange_append]
    rfl

theorem tensor_rightMul {a' b' : Poly S} (G : OpenHypergraph (tapeTheory T bool) a' b') :
    tensor (rightMul C F) (rightMul C G) ≈
      (rightMul C (tensor F G)).cast (append_mul a a' C) (append_mul b b' C) := by
  refine equiv_of_bijective
    { fV := (Equiv.sumProdDistrib _ _ _).symm
      fE := (Equiv.sumProdDistrib _ _ _).symm
      vlabel_fV := ?_
      elabel_fE := ?_
      src_fE := ?_
      tgt_fE := ?_ }
    (Equiv.bijective _) (Equiv.bijective _)
    (map_sumProdDistrib_symm _ _ _) (map_sumProdDistrib_symm _ _ _)
  · rintro (⟨v, z⟩ | ⟨v, z⟩) <;> rfl
  · rintro (⟨e, z⟩ | ⟨e, z⟩) <;> rfl
  · rintro (⟨e, z⟩ | ⟨e, z⟩) <;> exact map_map_eq₂₃ _ _ _ _ _ _ (by intro _; rfl)
  · rintro (⟨e, z⟩ | ⟨e, z⟩) <;> exact map_map_eq₂₃ _ _ _ _ _ _ (by intro _; rfl)

end laws

/-! ### The left distributor -/

section distrib

open OpenHypergraph

variable (A B B' : Poly S)

/-- The left distributor `A ⊗ (B + B') → A ⊗ B + A ⊗ B'`, on positions: the product lists, for
each monomial of `A`, those of `B` and then those of `B'`. -/
noncomputable def distFn : Fin (mul A (B ++ B')).length → Fin (mul A B ++ mul A B').length :=
  Sum.elim (appendL _ _) (appendR _ _) ∘ Sum.map (posOf A B) (posOf A B') ∘
    Equiv.prodSumDistrib _ _ _ ∘ Prod.map _root_.id (splitFn B B') ∘ pairOf A (B ++ B')

theorem bijective_distFn : Function.Bijective (distFn A B B') :=
  (bijective_appendElim _ _).comp (((bijective_posOf A B).sumMap (bijective_posOf A B')).comp
    ((Equiv.bijective _).comp ((Function.bijective_id.prodMap (bijective_splitFn B B')).comp
      (bijective_pairOf A (B ++ B')))))

theorem distFn_posOf_appendL (x : Fin A.length) (j : Fin B.length) :
    distFn A B B' (posOf A (B ++ B') (x, appendL B B' j)) = appendL _ _ (posOf A B (x, j)) := by
  simp [distFn]

theorem distFn_posOf_appendR (x : Fin A.length) (k : Fin B'.length) :
    distFn A B B' (posOf A (B ++ B') (x, appendR B B' k)) = appendR _ _ (posOf A B' (x, k)) := by
  simp [distFn]

theorem distFn_typed (i : Fin (mul A (B ++ B')).length) :
    (mul A B ++ mul A B')[distFn A B B' i] = (mul A (B ++ B'))[i] := by
  obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A (B ++ B')).2 i
  rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · simp only [distFn_posOf_appendL, getElem_appendL, getElem_posOf]
  · simp only [distFn_posOf_appendR, getElem_appendR, getElem_posOf]

/-- The left distributor `A ⊗ (B + B') → A ⊗ B + A ⊗ B'`: a permutation of the tapes. -/
noncomputable def leftDistrib :
    of (T := T) (bool := bool) (mul A (B ++ B')) ⟶ of (mul A B ++ mul A B') :=
  homOf (ofFn (distFn A B B') (distFn_typed A B B')) (rightMonogamous_ofFn _ _)
    (acyclic_ofFn _ _)

variable {A} {a b a' b' : Poly S}

/-- Whiskering a sum on the left is whiskering each summand, up to the left distributor. -/
theorem leftMul_tensor (F : OpenHypergraph (tapeTheory T bool) a b)
    (G : OpenHypergraph (tapeTheory T bool) a' b') :
    compose (leftMul A (tensor F G)) (ofFn (distFn A b b') (distFn_typed A b b')) ≈
      compose (ofFn (distFn A a a') (distFn_typed A a a'))
        (tensor (leftMul A F) (leftMul A G)) := by
  refine compose_ofFn_equiv _ _ _ _ (bijective_distFn A b b')
    { fV := Equiv.prodSumDistrib _ _ _
      fE := Equiv.prodSumDistrib _ _ _
      vlabel_fV := by rintro ⟨x, v | w⟩ <;> rfl
      elabel_fE := by rintro ⟨x, e | e⟩ <;> rfl
      src_fE := by
        rintro ⟨x, e | e⟩ <;> exact map_map_eq₂₃ _ _ _ _ _ _ (by intro _; rfl)
      tgt_fE := by
        rintro ⟨x, e | e⟩ <;> exact map_map_eq₂₃ _ _ _ _ _ _ (by intro _; rfl) }
    (Equiv.bijective _) (Equiv.bijective _) (fun i => ?_) (fun i => ?_)
  · obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A (a ++ a')).2 i
    rw [legL_leftMul, pairOf_posOf]
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [legL_tensor_appendL, distFn_posOf_appendL, legL_tensor_appendL, legL_leftMul,
        pairOf_posOf]
      rfl
    · rw [legL_tensor_appendR, distFn_posOf_appendR, legL_tensor_appendR, legL_leftMul,
        pairOf_posOf]
      rfl
  · obtain ⟨⟨x, y⟩, rfl⟩ := (bijective_posOf A (b ++ b')).2 i
    rw [legR_leftMul, pairOf_posOf]
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [OpenHypergraph.legR_tensor_appendL, distFn_posOf_appendL,
        OpenHypergraph.legR_tensor_appendL, legR_leftMul, pairOf_posOf]
      rfl
    · rw [OpenHypergraph.legR_tensor_appendR, distFn_posOf_appendR,
        OpenHypergraph.legR_tensor_appendR, legR_leftMul, pairOf_posOf]
      rfl

variable (C C' : Poly S)

/-- Whiskering on the right by a sum is the sum of the whiskerings, up to the left
distributor. -/
theorem rightMul_append (F : OpenHypergraph (tapeTheory T bool) a b) :
    compose (rightMul (C ++ C') F) (ofFn (distFn b C C') (distFn_typed b C C')) ≈
      compose (ofFn (distFn a C C') (distFn_typed a C C'))
        (tensor (rightMul C F) (rightMul C' F)) := by
  refine compose_ofFn_equiv _ _ _ _ (bijective_distFn b C C')
    { fV := Equiv.prodSumDistrib _ _ _ ∘ Prod.map _root_.id (splitFn C C')
      fE := Equiv.prodSumDistrib _ _ _ ∘ Prod.map _root_.id (splitFn C C')
      vlabel_fV := ?_
      elabel_fE := ?_
      src_fE := ?_
      tgt_fE := ?_ }
    ((Equiv.bijective _).comp (Function.bijective_id.prodMap (bijective_splitFn C C')))
    ((Equiv.bijective _).comp (Function.bijective_id.prodMap (bijective_splitFn C C')))
    (fun i => ?_) (fun i => ?_)
  · rintro ⟨v, y⟩
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · show Hypergraph.vlabel (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (v, splitFn C C' _)) =
        _ ++ (C ++ C')[appendL C C' j]
      rw [splitFn_appendL, getElem_appendL]
      rfl
    · show Hypergraph.vlabel (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (v, splitFn C C' _)) =
        _ ++ (C ++ C')[appendR C C' k]
      rw [splitFn_appendR, getElem_appendR]
      rfl
  · rintro ⟨e, y⟩
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · show Hypergraph.elabel (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (e, splitFn C C' _)) =
        TapeOp.monoRight (C ++ C')[appendL C C' j] _
      rw [splitFn_appendL, getElem_appendL]
      rfl
    · show Hypergraph.elabel (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (e, splitFn C C' _)) =
        TapeOp.monoRight (C ++ C')[appendR C C' k] _
      rw [splitFn_appendR, getElem_appendR]
      rfl
  · rintro ⟨e, y⟩
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · show Hypergraph.src (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (e, splitFn C C' _)) = _
      rw [splitFn_appendL]
      exact map_map_eq₂₂ _ _ _ _ _ fun v =>
        (congrArg (fun s => Equiv.prodSumDistrib _ _ _ (v, s)) (splitFn_appendL j)).symm
    · show Hypergraph.src (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (e, splitFn C C' _)) = _
      rw [splitFn_appendR]
      exact map_map_eq₂₂ _ _ _ _ _ fun v =>
        (congrArg (fun s => Equiv.prodSumDistrib _ _ _ (v, s)) (splitFn_appendR k)).symm
  · rintro ⟨e, y⟩
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · show Hypergraph.tgt (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (e, splitFn C C' _)) = _
      rw [splitFn_appendL]
      exact map_map_eq₂₂ _ _ _ _ _ fun v =>
        (congrArg (fun s => Equiv.prodSumDistrib _ _ _ (v, s)) (splitFn_appendL j)).symm
    · show Hypergraph.tgt (Hypergraph.union (rightMulGraph C F.graph) (rightMulGraph C' F.graph))
          (Equiv.prodSumDistrib _ _ _ (e, splitFn C C' _)) = _
      rw [splitFn_appendR]
      exact map_map_eq₂₂ _ _ _ _ _ fun v =>
        (congrArg (fun s => Equiv.prodSumDistrib _ _ _ (v, s)) (splitFn_appendR k)).symm
  · obtain ⟨⟨v, y⟩, rfl⟩ := (bijective_posOf a (C ++ C')).2 i
    rw [legL_rightMul, pairOf_posOf]
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [distFn_posOf_appendL, legL_tensor_appendL, legL_rightMul, pairOf_posOf]
      show Equiv.prodSumDistrib _ _ _ (_, splitFn C C' (appendL C C' j)) = _
      rw [splitFn_appendL]
      rfl
    · rw [distFn_posOf_appendR, legL_tensor_appendR, legL_rightMul, pairOf_posOf]
      show Equiv.prodSumDistrib _ _ _ (_, splitFn C C' (appendR C C' k)) = _
      rw [splitFn_appendR]
      rfl
  · obtain ⟨⟨v, y⟩, rfl⟩ := (bijective_posOf b (C ++ C')).2 i
    rw [legR_rightMul, pairOf_posOf]
    rcases append_cases y with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [distFn_posOf_appendL, OpenHypergraph.legR_tensor_appendL, legR_rightMul, pairOf_posOf]
      show Equiv.prodSumDistrib _ _ _ (_, splitFn C C' (appendL C C' j)) = _
      rw [splitFn_appendL]
      rfl
    · rw [distFn_posOf_appendR, OpenHypergraph.legR_tensor_appendR, legR_rightMul, pairOf_posOf]
      show Equiv.prodSumDistrib _ _ _ (_, splitFn C C' (appendR C C' k)) = _
      rw [splitFn_appendR]
      rfl

end distrib

end whisker

/-! ### Whiskering tape diagrams -/

section tape

variable (A C : Poly S)

/-- Whiskering by `A` on the left: a functor on tape diagrams. -/
def whiskerLeftFunctor : Tape T bool ⥤ Tape T bool where
  obj X := of (mul A X.obj.mono)
  map {X Y} f := ⟨Quotient.map (leftMul A) (fun _ _ h => leftMul_congr A h) f.hom, by
    obtain ⟨f, hf⟩ := f
    induction f using Boundary.hom_induction with | h F => ?_
    exact ⟨RightMonogamous.leftMul hf.1, Acyclic.leftMul hf.2⟩⟩
  map_id X := WideSubcategory.hom_ext (h := Quotient.sound (leftMul_id A X.obj.mono))
  map_comp {X Y Z} f g := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction f using Boundary.hom_induction with | h F => ?_
    induction g using Boundary.hom_induction with | h G => ?_
    exact WideSubcategory.hom_ext (h :=
      Quotient.sound (Setoid.symm (leftMul_compose A (G := G) hf.1.nodup)))

/-- Whiskering by `C` on the right: a functor on tape diagrams. -/
def whiskerRightFunctor : Tape T bool ⥤ Tape T bool where
  obj X := of (mul X.obj.mono C)
  map {X Y} f := ⟨Quotient.map (rightMul C) (fun _ _ h => rightMul_congr C h) f.hom, by
    obtain ⟨f, hf⟩ := f
    induction f using Boundary.hom_induction with | h F => ?_
    exact ⟨RightMonogamous.rightMul hf.1, Acyclic.rightMul hf.2⟩⟩
  map_id X := WideSubcategory.hom_ext (h := Quotient.sound (rightMul_id C X.obj.mono))
  map_comp {X Y Z} f g := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction f using Boundary.hom_induction with | h F => ?_
    induction g using Boundary.hom_induction with | h G => ?_
    exact WideSubcategory.hom_ext (h :=
      Quotient.sound (Setoid.symm (rightMul_compose C (G := G) hf.1.nodup)))

theorem whiskerLeftFunctor_obj (B : Poly S) :
    (whiskerLeftFunctor (T := T) (bool := bool) A).obj (of B) = of (mul A B) := rfl

theorem whiskerRightFunctor_obj (B : Poly S) :
    (whiskerRightFunctor (T := T) (bool := bool) C).obj (of B) = of (mul B C) := rfl

theorem whiskerLeftFunctor_map_homOf {a b : Poly S} (F : OpenHypergraph (tapeTheory T bool) a b)
    (h : F.RightMonogamous) (h' : F.Acyclic) :
    (whiskerLeftFunctor A).map (homOf F h h') =
      homOf (leftMul A F) (RightMonogamous.leftMul h) (Acyclic.leftMul h') := rfl

theorem whiskerRightFunctor_map_homOf {a b : Poly S} (F : OpenHypergraph (tapeTheory T bool) a b)
    (h : F.RightMonogamous) (h' : F.Acyclic) :
    (whiskerRightFunctor C).map (homOf F h h') =
      homOf (rightMul C F) (RightMonogamous.rightMul h) (Acyclic.rightMul h') := rfl

/-- The product of tape diagrams `f : A → B` and `g : C → D`: first `f ▷ C`, a copy of `f` for
each monomial of `C`, then `B ◁ g`, a copy of `g` for each monomial of `B`. -/
def tensorHom {A B C D : Poly S} (f : of (T := T) (bool := bool) A ⟶ of B)
    (g : of (T := T) (bool := bool) C ⟶ of D) :
    of (T := T) (bool := bool) (mul A C) ⟶ of (mul B D) :=
  (whiskerRightFunctor C).map f ≫ (whiskerLeftFunctor B).map g

end tape

/-! ### Tape diagrams of functions -/

section discrete

open OpenHypergraph

variable {A B C : Poly S}

/-- The tape diagram of a function `f` from the tapes of `A` to those of `B`, preserving what
they carry: the `i`-th tape of `A` is merged into the `f i`-th tape of `B`, and tapes of `B` hit
by no `i` are created empty. -/
def ofFn (f : Fin A.length → Fin B.length) (hf : ∀ i, B[f i] = A[i]) :
    of (T := T) (bool := bool) A ⟶ of B :=
  homOf (OpenHypergraph.ofFn f hf) (rightMonogamous_ofFn f hf) (acyclic_ofFn f hf)

theorem ofFn_congr {f g : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    (hg : ∀ i, B[g i] = A[i]) (h : ∀ i, f i = g i) :
    ofFn (T := T) (bool := bool) f hf = ofFn g hg := by
  obtain rfl : f = g := funext h
  rfl

theorem id_eq_ofFn (A : Poly S) :
    𝟙 (of (T := T) (bool := bool) A) = ofFn (fun i => i) (fun _ => rfl) :=
  WideSubcategory.hom_ext (h := Quotient.sound (id_equiv_ofFn (T := tapeTheory T bool) A))

theorem ofFn_comp_ofFn {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    {g : Fin B.length → Fin C.length} (hg : ∀ i, C[g i] = B[i]) :
    ofFn (T := T) (bool := bool) f hf ≫ ofFn g hg =
      ofFn (fun i => g (f i)) (fun i => (hg _).trans (hf i)) :=
  WideSubcategory.hom_ext (h := Quotient.sound (compose_ofFn f hf g hg))

theorem sum_ofFn {A' B' : Poly S} {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    {g : Fin A'.length → Fin B'.length} (hg : ∀ i, B'[g i] = A'[i]) :
    sum (ofFn (T := T) (bool := bool) f hf) (ofFn g hg) =
      ofFn (sumFn f g) (sumFn_typed f g hf hg) :=
  WideSubcategory.hom_ext (h := Quotient.sound (tensor_ofFn f g hf hg))

/-- The position in `A` of a position of `A ++ A`. -/
def mergeFn (A : Poly S) (i : Fin (A ++ A).length) : Fin A.length :=
  if h : (i : ℕ) < A.length then ⟨i, h⟩
  else ⟨i - A.length, by have := i.isLt; simp at this; omega⟩

theorem mergeFn_typed (A : Poly S) (i : Fin (A ++ A).length) : A[mergeFn A i] = (A ++ A)[i] := by
  unfold mergeFn
  split_ifs with h
  · simp [List.getElem_append_left h]
  · simp [List.getElem_append_right (Nat.le_of_not_lt h)]

/-- Merging two copies of `A`, tape by tape. -/
def mergeP (A : Poly S) : of (T := T) (bool := bool) (A ++ A) ⟶ of A :=
  ofFn (mergeFn A) (mergeFn_typed A)

/-- Creating every tape of `A`, empty. -/
def zeroP (A : Poly S) : of (T := T) (bool := bool) [] ⟶ of A :=
  ofFn (fun i => i.elim0) fun i => i.elim0

/-- Creating empty tapes and merging them into `A` does nothing. -/
theorem sum_zeroP_mergeP (A : Poly S) :
    (sum (zeroP A) (𝟙 (of A)) ≫ mergeP A : of (T := T) (bool := bool) ([] ++ A) ⟶ of A) =
      𝟙 (of A) := by
  rw [id_eq_ofFn, zeroP, mergeP, sum_ofFn, ofFn_comp_ofFn]
  refine ofFn_congr _ _ fun i => ?_
  obtain ⟨j, rfl⟩ : ∃ j, i = appendR [] A j := ⟨i, Fin.ext (by simp [appendR])⟩
  simp only [sumFn_appendR]
  exact Fin.ext (by simp [appendR, mergeFn])

variable (P Q : Poly S)

/-- The function of `P ◁ ofFn f`. -/
noncomputable def leftMulFn (f : Fin A.length → Fin B.length) (i : Fin (mul P A).length) :
    Fin (mul P B).length :=
  posOf P B ((pairOf P A i).1, f (pairOf P A i).2)

theorem leftMulFn_typed {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    (i : Fin (mul P A).length) : (mul P B)[leftMulFn P f i] = (mul P A)[i] := by
  simp only [leftMulFn, getElem_mul, pairOf_posOf, hf]

/-- The function of `ofFn f ▷ Q`. -/
noncomputable def rightMulFn (f : Fin A.length → Fin B.length) (i : Fin (mul A Q).length) :
    Fin (mul B Q).length :=
  posOf B Q (f (pairOf A Q i).1, (pairOf A Q i).2)

theorem rightMulFn_typed {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i])
    (i : Fin (mul A Q).length) : (mul B Q)[rightMulFn Q f i] = (mul A Q)[i] := by
  simp only [rightMulFn, getElem_mul, pairOf_posOf, hf]

theorem leftMul_ofFn {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    leftMul P (OpenHypergraph.ofFn (T := tapeTheory T bool) f hf) ≈
      OpenHypergraph.ofFn (leftMulFn P f) (leftMulFn_typed P hf) :=
  equiv_of_bijective
    { fV := posOf P B
      fE := fun p => p.2.elim
      vlabel_fV := fun p => getElem_posOf P B p
      elabel_fE := fun p => p.2.elim
      src_fE := fun p => p.2.elim
      tgt_fE := fun p => p.2.elim }
    (bijective_posOf P B) ⟨fun p => p.2.elim, fun e => e.elim⟩
    (by
      show (List.finRange P.length ×ˢ (List.finRange A.length).map f).map (posOf P B) =
        (List.finRange (mul P A).length).map
          ((posOf P B ∘ Prod.map _root_.id f) ∘ pairOf P A)
      rw [← List.map_map, map_finRange_pairOf, ← List.map_map, map_prodMap_product, List.map_id])
    (map_pairs_posOf P B)

theorem rightMul_ofFn {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    rightMul Q (OpenHypergraph.ofFn (T := tapeTheory T bool) f hf) ≈
      OpenHypergraph.ofFn (rightMulFn Q f) (rightMulFn_typed Q hf) :=
  equiv_of_bijective
    { fV := posOf B Q
      fE := fun p => p.1.elim
      vlabel_fV := fun p => getElem_posOf B Q p
      elabel_fE := fun p => p.1.elim
      src_fE := fun p => p.1.elim
      tgt_fE := fun p => p.1.elim }
    (bijective_posOf B Q) ⟨fun p => p.1.elim, fun e => e.elim⟩
    (by
      show ((List.finRange A.length).map f ×ˢ List.finRange Q.length).map (posOf B Q) =
        (List.finRange (mul A Q).length).map
          ((posOf B Q ∘ Prod.map f _root_.id) ∘ pairOf A Q)
      rw [← List.map_map, map_finRange_pairOf, ← List.map_map, map_prodMap_product, List.map_id])
    (map_pairs_posOf B Q)

theorem whiskerLeftFunctor_map_ofFn {f : Fin A.length → Fin B.length} (hf : ∀ i, B[f i] = A[i]) :
    (whiskerLeftFunctor P).map (ofFn (T := T) (bool := bool) f hf) =
      ofFn (leftMulFn P f) (leftMulFn_typed P hf) :=
  WideSubcategory.hom_ext (h := Quotient.sound (leftMul_ofFn P hf))

theorem whiskerRightFunctor_map_ofFn {f : Fin A.length → Fin B.length}
    (hf : ∀ i, B[f i] = A[i]) :
    (whiskerRightFunctor Q).map (ofFn (T := T) (bool := bool) f hf) =
      ofFn (rightMulFn Q f) (rightMulFn_typed Q hf) :=
  WideSubcategory.hom_ext (h := Quotient.sound (rightMul_ofFn Q hf))

end discrete

end Tape

end Dataflow
