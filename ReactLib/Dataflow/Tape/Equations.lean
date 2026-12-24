/-
Equations between tape diagrams, and the category of tape diagrams up to them.

Tape diagrams up to isomorphism do not form a rig category: whiskering copies diagrams, so that
the two ways of putting `t` and `s` side by side, `(t ▷ C) ≫ (B ◁ s)` and `(A ◁ s) ≫ (t ▷ D)`,
have different numbers of copies of `t` and `s` as soon as `t` merges or creates tapes. We
quotient tape diagrams by a few equations on generators (`TapeAxiom`), closed under composition
and sums (`TapeEq`):

* string diagrams on a tape compose as string diagrams;
* merging and creating tapes is natural with respect to string diagrams and branches;
* branching is natural with respect to the data that it does not inspect;
* two branches on independent Booleans commute.

Every equation, with a monomial added on the left or the right of all its tapes, is again an
equation, up to equalities of boundaries. So whiskering, and with it the product of tape
diagrams, respects the equations (`TapeEq.whiskerLeft`, `TapeEq.whiskerRight`).
-/
import Mathlib.CategoryTheory.Quotient
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Dataflow.Tape.Product

namespace Dataflow

open CategoryTheory MonoidalCategory Poly

universe u

variable {S : Type} {Op : Type u}

namespace Poly

theorem singleton_mul (X : Mono S) (C : Poly S) : mul [X] C = C.map (X ++ ·) := by
  rw [mul_cons, nil_mul, List.append_nil]

theorem mul_singleton (A : Poly S) (Z : Mono S) : mul A [Z] = A.map (· ++ Z) := by
  induction A with
  | nil => rfl
  | cons X A ih => rw [mul_cons, ih]; rfl

end Poly

namespace Boundary

variable {T : Theory S Op}

/-! Coherence of whiskerings, along equalities of monomials. -/

theorem whisker_assoc_eq (W : Mono S) {X X' : Mono S} (h : of (T := T) X ⟶ of X')
    (Y : Mono S) :
    (of W ◁ h ▷ of Y) ≫ eqToHom (congrArg of (List.append_assoc W X' Y).symm) =
      eqToHom (congrArg of (List.append_assoc W X Y).symm) ≫ ((of W ◁ h) ▷ of Y) := by
  show _ ≫ (α_ (of W) (of X') (of Y)).inv = (α_ (of W) (of X) (of Y)).inv ≫ _
  rw [whisker_assoc]
  simp

theorem whisker_assoc_eq' (X : Mono S) {Y Y' : Mono S} (k : of (T := T) Y ⟶ of Y')
    (V : Mono S) :
    ((of X ◁ k) ▷ of V) ≫ eqToHom (congrArg of (List.append_assoc X Y' V)) =
      eqToHom (congrArg of (List.append_assoc X Y V)) ≫ (of X ◁ k ▷ of V) := by
  show _ ≫ (α_ (of X) (of Y') (of V)).hom = (α_ (of X) (of Y) (of V)).hom ≫ _
  rw [whisker_assoc]
  simp
  rfl

theorem tensor_whiskerLeft_eq (W X : Mono S) {Y Y' : Mono S} (k : of (T := T) Y ⟶ of Y') :
    (of W ◁ of X ◁ k) ≫ eqToHom (congrArg of (List.append_assoc W X Y').symm) =
      eqToHom (congrArg of (List.append_assoc W X Y).symm) ≫ (of (W ++ X) ◁ k) := by
  show _ ≫ (α_ (of W) (of X) (of Y')).inv = (α_ (of W) (of X) (of Y)).inv ≫ ((of W ⊗ of X) ◁ k)
  rw [tensor_whiskerLeft]
  simp

theorem whiskerRight_tensor_eq {X X' : Mono S} (h : of (T := T) X ⟶ of X') (Y V : Mono S) :
    ((h ▷ of Y) ▷ of V) ≫ eqToHom (congrArg of (List.append_assoc X' Y V)) =
      eqToHom (congrArg of (List.append_assoc X Y V)) ≫ (h ▷ of (Y ++ V)) := by
  show _ ≫ (α_ (of X') (of Y) (of V)).hom = (α_ (of X) (of Y) (of V)).hom ≫ (h ▷ (of Y ⊗ of V))
  rw [whiskerRight_tensor]
  simp

theorem whiskerLeft_eq_of_eq (X : Mono S) {a b a' b' : Mono S} {M : of (T := T) a ⟶ of b}
    {N : of (T := T) a' ⟶ of b'} (ha : a = a') (hb : b = b')
    (e : M ≫ eqToHom (congrArg of hb) = eqToHom (congrArg of ha) ≫ N) :
    (of X ◁ M) ≫ eqToHom (congrArg of (congrArg (X ++ ·) hb)) =
      eqToHom (congrArg of (congrArg (X ++ ·) ha)) ≫ (of X ◁ N) := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e
  subst e
  show (of X ◁ M) ≫ 𝟙 _ = 𝟙 _ ≫ (of X ◁ M)
  simp

end Boundary

namespace Tape

variable {T : Theory S Op} {bool : S}

open OpenHypergraph

/-- The object of a polynomial, in tapes over `T` with Boolean sort `bool`. -/
local notation "ob" => of (T := T) (bool := bool)

theorem of_injective {A B : Poly S} (h : ob A = ob B) : A = B :=
  congrArg (fun X : Tape T bool => X.obj.mono) h

/-! ### Equality up to equalities of boundaries -/

/-- `f` and `g` are equal up to equalities of their boundaries. -/
def CastEq {A B A' B' : Poly S} (f : ob A ⟶ ob B) (g : ob A' ⟶ ob B') : Prop :=
  ∃ (hA : A = A') (hB : B = B'), f ≫ eqToHom (congrArg of hB) = eqToHom (congrArg of hA) ≫ g

namespace CastEq

variable {A B C D A' B' C' D' A'' B'' : Poly S}

theorem of_eq {f g : ob A ⟶ ob B} (h : f = g) : CastEq f g :=
  ⟨rfl, rfl, by simp [h]⟩

theorem refl (f : ob A ⟶ ob B) : CastEq f f := of_eq rfl

theorem eq {f g : ob A ⟶ ob B} (h : CastEq f g) : f = g := by
  obtain ⟨_, _, h⟩ := h
  simpa using h

theorem symm {f : ob A ⟶ ob B} {g : ob A' ⟶ ob B'} (h : CastEq f g) : CastEq g f := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact of_eq (by simpa using h.symm)

theorem trans {f : ob A ⟶ ob B} {g : ob A' ⟶ ob B'} {k : ob A'' ⟶ ob B''} (h : CastEq f g)
    (h' : CastEq g k) : CastEq f k := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨rfl, rfl, h'⟩ := h'
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h h'
  exact of_eq (h.trans h')

theorem comp {f : ob A ⟶ ob B} {g : ob B ⟶ ob C} {f' : ob A' ⟶ ob B'} {g' : ob B' ⟶ ob C'}
    (hf : CastEq f f') (hg : CastEq g g') : CastEq (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨_, rfl, hg⟩ := hg
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg
  exact of_eq (by rw [hf, hg])

theorem sum {f : ob A ⟶ ob B} {g : ob C ⟶ ob D} {f' : ob A' ⟶ ob B'} {g' : ob C' ⟶ ob D'}
    (hf : CastEq f f') (hg : CastEq g g') : CastEq (Tape.sum f g) (Tape.sum f' g') := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨rfl, rfl, hg⟩ := hg
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg
  exact of_eq (by rw [hf, hg])

theorem of_eqToHom {h : ob A = ob B} {h' : ob A' = ob B'} (hA : A = A') :
    CastEq (eqToHom h) (eqToHom h') := by
  obtain rfl := of_injective h
  obtain rfl := of_injective h'
  subst hA
  exact refl _

theorem eqToHom_comp {h : ob A' = ob A} (f : ob A ⟶ ob B) : CastEq (eqToHom h ≫ f) f := by
  obtain rfl := of_injective h
  exact of_eq (by simp)

theorem comp_eqToHom {h : ob B = ob B'} (f : ob A ⟶ ob B) : CastEq (f ≫ eqToHom h) f := by
  obtain rfl := of_injective h
  exact of_eq (by simp)

end CastEq

/-- Tape diagrams of open hypergraphs that are isomorphic up to equalities of boundaries. -/
theorem castEq_homOf {a b a' b' : Poly S} {f : ob a ⟶ ob b} {g : ob a' ⟶ ob b'}
    (F : OpenHypergraph (tapeTheory T bool) a b) (G : OpenHypergraph (tapeTheory T bool) a' b')
    (hf : f.hom = Boundary.homOf F) (hg : g.hom = Boundary.homOf G) (ha : a = a') (hb : b = b')
    (h : F.cast ha hb ≈ G) : CastEq f g := by
  subst ha hb
  exact CastEq.of_eq (WideSubcategory.hom_ext (h := hf.trans ((Quotient.sound h).trans hg.symm)))

theorem castEq_homOf' {a b a' b' : Poly S} {f : ob a ⟶ ob b} {g : ob a' ⟶ ob b'}
    (F : OpenHypergraph (tapeTheory T bool) a b) (G : OpenHypergraph (tapeTheory T bool) a' b')
    (hf : f.hom = Boundary.homOf F) (hg : g.hom = Boundary.homOf G) (ha : a' = a) (hb : b' = b)
    (h : F ≈ G.cast ha hb) : CastEq f g := by
  subst ha hb
  exact CastEq.of_eq (WideSubcategory.hom_ext (h := hf.trans ((Quotient.sound h).trans hg.symm)))

/-! ### Relabelling tape diagrams -/

section relabel

variable (φ : Theory.Hom (tapeTheory T bool) (tapeTheory T bool))

/-- Relabelling tape diagrams along a morphism of the theory of tapes: a functor. -/
def relabelFunctor : Tape T bool ⥤ Tape T bool where
  obj X := of (X.obj.mono.map φ.sort)
  map {X Y} f := ⟨Quotient.map (relabel φ) (fun _ _ h => relabel_congr φ h) f.hom, by
    obtain ⟨f, hf⟩ := f
    induction f using Boundary.hom_induction with | h F => ?_
    exact ⟨OpenHypergraph.RightMonogamous.relabel φ hf.1,
      OpenHypergraph.Acyclic.relabel φ hf.2⟩⟩
  map_id X := WideSubcategory.hom_ext (h := Quotient.sound (relabel_id φ X.obj.mono))
  map_comp {X Y Z} f g := by
    obtain ⟨f, hf⟩ := f
    obtain ⟨g, hg⟩ := g
    induction f using Boundary.hom_induction with | h F => ?_
    induction g using Boundary.hom_induction with | h G => ?_
    exact WideSubcategory.hom_ext (h := Quotient.sound (Setoid.symm (relabel_compose φ F G)))

theorem relabelFunctor_obj (A : Poly S) :
    (relabelFunctor φ).obj (ob A) = of (A.map φ.sort) := rfl

/-- Relabelling a sum is summing the relabellings. -/
theorem castEq_relabel_sum {A B A' B' : Poly S} (f : ob A ⟶ ob B) (g : ob A' ⟶ ob B') :
    CastEq ((relabelFunctor φ).map (sum f g))
      (sum ((relabelFunctor φ).map f) ((relabelFunctor φ).map g)) := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  induction f using Boundary.hom_induction with | h F => ?_
  induction g using Boundary.hom_induction with | h G => ?_
  exact castEq_homOf ((tensor F G).relabel φ) (tensor (F.relabel φ) (G.relabel φ)) rfl rfl
    (List.map_append ..) (List.map_append ..) (relabel_tensor φ F G)

/-- Relabelling a box is the box of the image of its operation. -/
theorem castEq_relabel_box (o : TapeOp T) :
    CastEq ((relabelFunctor φ).map (homOf (box (T := tapeTheory T bool) o) (monogamous_box _).2
      (acyclic_box _)))
      (homOf (box (φ.op o)) (monogamous_box _).2 (acyclic_box _)) := by
  exact castEq_homOf' ((box o).relabel φ) (box (φ.op o)) rfl rfl (φ.dom_op o) (φ.cod_op o)
    (relabel_box φ o)

/-- Relabelling the tape diagram of a function is the tape diagram of the same function. -/
theorem castEq_relabel_ofFn {A B A' B' : Poly S} {f : Fin A.length → Fin B.length}
    (hf : ∀ i, B[f i] = A[i]) {g : Fin A'.length → Fin B'.length} (hg : ∀ i, B'[g i] = A'[i])
    (hA : A.map φ.sort = A') (hB : B.map φ.sort = B')
    (h : ∀ i : Fin A.length,
      (g (Fin.cast (by rw [← hA, List.length_map]) i) : ℕ) = f i) :
    CastEq ((relabelFunctor φ).map (ofFn f hf)) (ofFn g hg) := by
  subst hA hB
  refine castEq_homOf ((OpenHypergraph.ofFn f hf).relabel φ) (OpenHypergraph.ofFn g hg) rfl rfl
    rfl rfl ?_
  have hl : B.length = (B.map φ.sort).length := (List.length_map _).symm
  refine equiv_of_bijective
    { fV := Fin.cast hl
      fE := _root_.id
      vlabel_fV := fun (i : Fin B.length) => by
        show (B.map φ.sort)[(Fin.cast _ i : ℕ)] = φ.sort B[(i : ℕ)]
        simp
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    (finCongr hl).bijective Function.bijective_id ?_ ?_
  · show ((List.finRange A.length).map f).map (Fin.cast hl) =
      (List.finRange (A.map φ.sort).length).map g
    rw [← map_finRange_cast (List.length_map _).symm g, List.map_map]
    exact List.map_congr_left fun i _ => Fin.ext (h i).symm
  · exact map_finRange_cast' hl

end relabel

/-! ### Whiskering by a monomial is relabelling -/

section single

variable {a b : Poly S}

theorem leftMul_single (W : Mono S) (F : OpenHypergraph (tapeTheory T bool) a b) :
    (leftMul [W] F).cast (singleton_mul W a) (singleton_mul W b) ≈ F.relabel (monoLeft W) :=
  equiv_of_bijective
    { fV := Prod.snd
      fE := Prod.snd
      vlabel_fV := fun p => by
        show W ++ _ = [W][p.1] ++ _
        simp
      elabel_fE := fun p => by
        show TapeOp.monoLeft W _ = TapeOp.monoLeft [W][p.1] _
        simp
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

theorem rightMul_single (Z : Mono S) (F : OpenHypergraph (tapeTheory T bool) a b) :
    (rightMul [Z] F).cast (mul_singleton a Z) (mul_singleton b Z) ≈ F.relabel (monoRight Z) :=
  equiv_of_bijective
    { fV := Prod.fst
      fE := Prod.fst
      vlabel_fV := fun p => by
        show _ ++ Z = _ ++ [Z][p.2]
        simp
      elabel_fE := fun p => by
        show TapeOp.monoRight Z _ = TapeOp.monoRight [Z][p.2] _
        simp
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

theorem castEq_whiskerLeft_single (W : Mono S) {A B : Poly S} (f : ob A ⟶ ob B) :
    CastEq ((whiskerLeftFunctor [W]).map f) ((relabelFunctor (monoLeft W)).map f) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (leftMul [W] F) (F.relabel (monoLeft W)) rfl rfl (singleton_mul W A)
    (singleton_mul W B) (leftMul_single W F)

theorem castEq_whiskerRight_single (Z : Mono S) {A B : Poly S} (f : ob A ⟶ ob B) :
    CastEq ((whiskerRightFunctor [Z]).map f) ((relabelFunctor (monoRight Z)).map f) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact castEq_homOf (rightMul [Z] F) (F.relabel (monoRight Z)) rfl rfl (mul_singleton A Z)
    (mul_singleton B Z) (rightMul_single Z F)

end single

/-! ### Generators up to equalities of boundaries -/

section generators

variable {A B : Poly S}

theorem mergeFn_val (A : Poly S) (i : Fin (A ++ A).length) :
    (mergeFn A i : ℕ) = if (i : ℕ) < A.length then (i : ℕ) else (i : ℕ) - A.length := by
  unfold mergeFn
  split_ifs <;> rfl

/-- The function swapping the two middle tapes of four. -/
def swapMidFn (P : Mono S) : Fin [P, P, P, P].length → Fin [P, P, P, P].length :=
  ![0, 2, 1, 3]

theorem swapMidFn_typed (P : Mono S) (i : Fin [P, P, P, P].length) :
    [P, P, P, P][swapMidFn P i] = [P, P, P, P][i] := by
  fin_cases i <;> rfl

/-- Swapping the two middle tapes of four tapes carrying `P`. -/
def swapMid (P : Mono S) : ob [P, P, P, P] ⟶ ob [P, P, P, P] :=
  ofFn (swapMidFn P) (swapMidFn_typed P)

theorem castEq_branch {X Y X' Y' : Mono S} (hX : X = X') (hY : Y = Y') :
    CastEq (branch (T := T) (bool := bool) X Y) (branch X' Y') := by
  subst hX hY
  exact .refl _

theorem castEq_ofDiagram {a b a' b' : Mono S} {h : Boundary.of (T := T) a ⟶ Boundary.of b}
    {h' : Boundary.of (T := T) a' ⟶ Boundary.of b'} (ha : a = a') (hb : b = b')
    (e : h ≫ eqToHom (congrArg Boundary.of hb) = eqToHom (congrArg Boundary.of ha) ≫ h') :
    CastEq (ofDiagram (bool := bool) h) (ofDiagram h') := by
  subst ha hb
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at e
  subst e
  exact .refl _

variable (φ : Theory.Hom (tapeTheory T bool) (tapeTheory T bool))

namespace CastEq

variable {A B C A' B' C' : Poly S}

theorem relabel_comp {f : ob A ⟶ ob B} {g : ob B ⟶ ob C} {f' : ob A' ⟶ ob B'}
    {g' : ob B' ⟶ ob C'} (hf : CastEq ((relabelFunctor φ).map f) f')
    (hg : CastEq ((relabelFunctor φ).map g) g') :
    CastEq ((relabelFunctor φ).map (f ≫ g)) (f' ≫ g') := by
  rw [Functor.map_comp]
  exact hf.comp hg

theorem relabel_sum {A₁ B₁ A₁' B₁' : Poly S} {f : ob A ⟶ ob B} {g : ob A₁ ⟶ ob B₁}
    {f' : ob A' ⟶ ob B'} {g' : ob A₁' ⟶ ob B₁'} (hf : CastEq ((relabelFunctor φ).map f) f')
    (hg : CastEq ((relabelFunctor φ).map g) g') :
    CastEq ((relabelFunctor φ).map (Tape.sum f g)) (Tape.sum f' g') :=
  (castEq_relabel_sum φ f g).trans (hf.sum hg)

theorem relabel_id (h : A.map φ.sort = A') :
    CastEq ((relabelFunctor φ).map (𝟙 (ob A))) (𝟙 (ob A')) := by
  subst h
  exact of_eq ((relabelFunctor φ).map_id _)

theorem relabel_eqToHom {p : ob A = ob B} {p' : ob A' = ob B'} (h : A.map φ.sort = A') :
    CastEq ((relabelFunctor φ).map (eqToHom p)) (eqToHom p') := by
  rw [eqToHom_map]
  exact of_eqToHom h

theorem relabel_mergeP (h : A.map φ.sort = A') :
    CastEq ((relabelFunctor φ).map (mergeP A)) (mergeP A') := by
  have hl : A'.length = A.length := by rw [← h, List.length_map]
  refine castEq_relabel_ofFn φ _ _ (by rw [List.map_append, h]) h fun i => ?_
  simp only [mergeFn_val, Fin.val_cast, hl]

theorem relabel_zeroP (h : A.map φ.sort = A') :
    CastEq ((relabelFunctor φ).map (zeroP A)) (zeroP A') :=
  castEq_relabel_ofFn φ _ _ rfl h fun i => i.elim0

theorem relabel_swapMid {P P' : Mono S} (h : φ.sort P = P') :
    CastEq ((relabelFunctor φ).map (swapMid P)) (swapMid P') :=
  castEq_relabel_ofFn φ _ _ (by simp [h]) (by simp [h]) fun i => by fin_cases i <;> rfl

end CastEq

theorem castEq_relabel_branch_left (W X Y : Mono S) :
    CastEq ((relabelFunctor (monoLeft W)).map (branch (T := T) (bool := bool) X Y))
      (branch (W ++ X) Y) :=
  castEq_relabel_box _ (.branch X Y)

theorem castEq_relabel_branch_right (Z X Y : Mono S) :
    CastEq ((relabelFunctor (monoRight Z)).map (branch (T := T) (bool := bool) X Y))
      (branch X (Y ++ Z)) :=
  castEq_relabel_box _ (.branch X Y)

theorem castEq_relabel_ofDiagram_left (W : Mono S) {a b : Mono S}
    (h : Boundary.of (T := T) a ⟶ Boundary.of b) :
    CastEq ((relabelFunctor (monoLeft (bool := bool) W)).map (ofDiagram h))
      (ofDiagram (a := W ++ a) (b := W ++ b) (Boundary.of W ◁ h)) :=
  castEq_relabel_box _ (.diagram h)

theorem castEq_relabel_ofDiagram_right (Z : Mono S) {a b : Mono S}
    (h : Boundary.of (T := T) a ⟶ Boundary.of b) :
    CastEq ((relabelFunctor (monoRight (bool := bool) Z)).map (ofDiagram h))
      (ofDiagram (a := a ++ Z) (b := b ++ Z) (h ▷ Boundary.of Z)) :=
  castEq_relabel_box _ (.diagram h)

end generators

/-! ### The equations -/

/-- The generating equations between tape diagrams. -/
inductive TapeAxiom : ⦃X Y : Tape T bool⦄ → (X ⟶ Y) → (X ⟶ Y) → Prop
  /-- String diagrams on a tape: identities. -/
  | diagram_id (a : Mono S) : TapeAxiom (ofDiagram (𝟙 (Boundary.of a))) (𝟙 (ob [a]))
  /-- String diagrams on a tape: composites. -/
  | diagram_comp {a b c : Mono S} (h : Boundary.of (T := T) a ⟶ Boundary.of b)
      (k : Boundary.of (T := T) b ⟶ Boundary.of c) :
      TapeAxiom (ofDiagram (h ≫ k)) (ofDiagram h ≫ ofDiagram k)
  /-- Merging tapes is natural with respect to string diagrams. -/
  | merge_diagram {a b : Mono S} (h : Boundary.of (T := T) a ⟶ Boundary.of b) :
      TapeAxiom (sum (ofDiagram h) (ofDiagram h) ≫ mergeP [b]) (mergeP [a] ≫ ofDiagram h)
  /-- Merging tapes is natural with respect to branches. -/
  | merge_branch (X Y : Mono S) :
      TapeAxiom (sum (branch X Y) (branch X Y) ≫ mergeP [X ++ Y, X ++ Y])
        (mergeP [X ++ bool :: Y] ≫ branch X Y)
  /-- Creating tapes is natural with respect to string diagrams. -/
  | zero_diagram {a b : Mono S} (h : Boundary.of (T := T) a ⟶ Boundary.of b) :
      TapeAxiom (zeroP [a] ≫ ofDiagram h) (zeroP [b])
  /-- Creating tapes is natural with respect to branches. -/
  | zero_branch (X Y : Mono S) :
      TapeAxiom (zeroP [X ++ bool :: Y] ≫ branch X Y) (zeroP [X ++ Y, X ++ Y])
  /-- Branching is natural with respect to the data before the Boolean. -/
  | branch_left (X X' Y : Mono S) (h : Boundary.of (T := T) X ⟶ Boundary.of X') :
      TapeAxiom (branch X Y ≫ sum (ofDiagram (a := X ++ Y) (b := X' ++ Y) (h ▷ Boundary.of Y))
          (ofDiagram (a := X ++ Y) (b := X' ++ Y) (h ▷ Boundary.of Y)))
        (ofDiagram (a := X ++ bool :: Y) (b := X' ++ bool :: Y) (h ▷ Boundary.of (bool :: Y)) ≫
          branch X' Y)
  /-- Branching is natural with respect to the data after the Boolean. -/
  | branch_right (X Y Y' : Mono S) (k : Boundary.of (T := T) Y ⟶ Boundary.of Y') :
      TapeAxiom (branch X Y ≫ sum (ofDiagram (a := X ++ Y) (b := X ++ Y') (Boundary.of X ◁ k))
          (ofDiagram (a := X ++ Y) (b := X ++ Y') (Boundary.of X ◁ k)))
        (ofDiagram (a := X ++ bool :: Y) (b := X ++ bool :: Y')
          (Boundary.of X ◁ Boundary.of [bool] ◁ k) ≫ branch X Y')
  /-- Branches on two Booleans commute, up to the order of the four resulting tapes. -/
  | branch_branch (X Y Z : Mono S) :
      TapeAxiom (branch X (Y ++ bool :: Z) ≫ eqToHom (congrArg of (by simp)) ≫
          sum (branch (X ++ Y) Z) (branch (X ++ Y) Z))
        (eqToHom (congrArg of (by simp)) ≫ branch (X ++ bool :: Y) Z ≫
          eqToHom (congrArg of (by simp)) ≫ sum (branch X (Y ++ Z)) (branch X (Y ++ Z)) ≫
          eqToHom (congrArg of (by simp)) ≫ swapMid ((X ++ Y) ++ Z))

/-- Equality of tape diagrams: the congruence generated by `TapeAxiom` for composition and sums.
-/
inductive TapeEq : ⦃X Y : Tape T bool⦄ → (X ⟶ Y) → (X ⟶ Y) → Prop
  | ax {X Y : Tape T bool} {f g : X ⟶ Y} : TapeAxiom f g → TapeEq f g
  | refl {X Y : Tape T bool} (f : X ⟶ Y) : TapeEq f f
  | symm {X Y : Tape T bool} {f g : X ⟶ Y} : TapeEq f g → TapeEq g f
  | trans {X Y : Tape T bool} {f g h : X ⟶ Y} : TapeEq f g → TapeEq g h → TapeEq f h
  | comp {X Y Z : Tape T bool} {f f' : X ⟶ Y} {g g' : Y ⟶ Z} :
      TapeEq f f' → TapeEq g g' → TapeEq (f ≫ g) (f' ≫ g')
  | sum {A B A' B' : Poly S} {f f' : ob A ⟶ ob B} {g g' : ob A' ⟶ ob B'} :
      TapeEq f f' → TapeEq g g' → TapeEq (sum f g) (sum f' g')

instance : Congruence (TapeEq (T := T) (bool := bool)) where
  equivalence := ⟨TapeEq.refl, TapeEq.symm, TapeEq.trans⟩
  comp_left f _ _ h := TapeEq.comp (TapeEq.refl f) h
  comp_right g h := TapeEq.comp h (TapeEq.refl g)

theorem TapeEq.of_castEq {A B A' B' : Poly S} {f g : ob A ⟶ ob B} {f' g' : ob A' ⟶ ob B'}
    (hf : CastEq f f') (hg : CastEq g g') (h : TapeEq f' g') : TapeEq f g := by
  obtain ⟨rfl, rfl, hf⟩ := hf
  obtain ⟨_, _, hg⟩ := hg
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hf hg
  subst hf hg
  exact h

/-! ### The equations are closed under whiskering by a monomial -/

section closure

@[simp] theorem monoLeft_sort (W : Mono S) :
    (monoLeft (T := T) (bool := bool) W).sort = (W ++ ·) := rfl

@[simp] theorem monoRight_sort (Z : Mono S) :
    (monoRight (T := T) (bool := bool) Z).sort = (· ++ Z) := rfl

open Boundary in
/-- Each equation, with `W` added on the left of every tape, is an equation. -/
theorem TapeAxiom.relabel_monoLeft (W : Mono S) {X Y : Tape T bool} {f g : X ⟶ Y}
    (h : TapeAxiom f g) :
    TapeEq ((relabelFunctor (monoLeft W)).map f) ((relabelFunctor (monoLeft W)).map g) := by
  cases h with
  | diagram_id a =>
    refine TapeEq.of_castEq ?_ (CastEq.relabel_id _ (by simp)) (.ax (.diagram_id (W ++ a)))
    exact (castEq_relabel_ofDiagram_left W _).trans
      (.of_eq (congrArg (ofDiagram (a := W ++ a) (b := W ++ a)) (whiskerLeft_id _ _)))
  | diagram_comp h k =>
    refine TapeEq.of_castEq ?_ (CastEq.relabel_comp _ (castEq_relabel_ofDiagram_left W h)
      (castEq_relabel_ofDiagram_left W k)) (.ax (.diagram_comp (Boundary.of W ◁ h)
        (Boundary.of W ◁ k)))
    exact (castEq_relabel_ofDiagram_left W _).trans
      (.of_eq (congrArg (ofDiagram (a := W ++ _) (b := W ++ _)) (whiskerLeft_comp _ _ _)))
  | merge_diagram h =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_sum _ (castEq_relabel_ofDiagram_left W h)
        (castEq_relabel_ofDiagram_left W h)) (CastEq.relabel_mergeP _ (by simp)))
      (CastEq.relabel_comp _ (CastEq.relabel_mergeP _ (by simp))
        (castEq_relabel_ofDiagram_left W h))
      (.ax (.merge_diagram (Boundary.of W ◁ h)))
  | merge_branch X Y =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_sum _ (castEq_relabel_branch_left W X Y)
        (castEq_relabel_branch_left W X Y)) (CastEq.relabel_mergeP _ (by simp)))
      (CastEq.relabel_comp _ (CastEq.relabel_mergeP _ (by simp))
        (castEq_relabel_branch_left W X Y))
      (.ax (.merge_branch (W ++ X) Y))
  | zero_diagram h =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_zeroP _ (by simp))
        (castEq_relabel_ofDiagram_left W h))
      (CastEq.relabel_zeroP _ (by simp))
      (.ax (.zero_diagram (Boundary.of W ◁ h)))
  | zero_branch X Y =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_zeroP _ (by simp))
        (castEq_relabel_branch_left W X Y))
      (CastEq.relabel_zeroP _ (by simp))
      (.ax (.zero_branch (W ++ X) Y))
  | branch_left X X' Y h =>
    have e : ∀ Y : Mono S, CastEq ((relabelFunctor (monoLeft (bool := bool) W)).map
        (ofDiagram (a := X ++ Y) (b := X' ++ Y) (h ▷ Boundary.of Y)))
        (ofDiagram (a := (W ++ X) ++ Y) (b := (W ++ X') ++ Y)
          ((Boundary.of W ◁ h) ▷ Boundary.of Y)) := fun Y =>
      (castEq_relabel_ofDiagram_left W _).trans (castEq_ofDiagram (List.append_assoc ..).symm
        (List.append_assoc ..).symm (whisker_assoc_eq W h _))
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (castEq_relabel_branch_left W X Y)
        (CastEq.relabel_sum _ (e Y) (e Y)))
      (CastEq.relabel_comp _ (e (bool :: Y)) (castEq_relabel_branch_left W X' Y))
      (.ax (.branch_left (W ++ X) (W ++ X') Y (Boundary.of W ◁ h)))
  | branch_right X Y Y' k =>
    have e : CastEq ((relabelFunctor (monoLeft (bool := bool) W)).map
        (ofDiagram (a := X ++ Y) (b := X ++ Y') (Boundary.of X ◁ k)))
        (ofDiagram (a := (W ++ X) ++ Y) (b := (W ++ X) ++ Y') (Boundary.of (W ++ X) ◁ k)) :=
      (castEq_relabel_ofDiagram_left W _).trans
        (castEq_ofDiagram (List.append_assoc ..).symm
          (List.append_assoc ..).symm (tensor_whiskerLeft_eq W X k))
    have e' : CastEq ((relabelFunctor (monoLeft (bool := bool) W)).map
        (ofDiagram (a := X ++ bool :: Y) (b := X ++ bool :: Y')
          (Boundary.of X ◁ Boundary.of [bool] ◁ k)))
        (ofDiagram (a := (W ++ X) ++ bool :: Y) (b := (W ++ X) ++ bool :: Y')
          (Boundary.of (W ++ X) ◁ Boundary.of [bool] ◁ k)) :=
      (castEq_relabel_ofDiagram_left W _).trans
        (castEq_ofDiagram (List.append_assoc ..).symm
          (List.append_assoc ..).symm (tensor_whiskerLeft_eq W X (Boundary.of [bool] ◁ k)))
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (castEq_relabel_branch_left W X Y) (CastEq.relabel_sum _ e e))
      (CastEq.relabel_comp _ e' (castEq_relabel_branch_left W X Y'))
      (.ax (.branch_right (W ++ X) Y Y' k))
  | branch_branch X Y Z =>
    have b := (castEq_relabel_branch_left (T := T) (bool := bool) W (X ++ Y) Z).trans
      (castEq_branch (List.append_assoc ..).symm rfl)
    have b' := castEq_relabel_branch_left (T := T) (bool := bool) W X (Y ++ Z)
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (castEq_relabel_branch_left W X _)
        (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
          (CastEq.relabel_sum _ b b)))
      (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
        (CastEq.relabel_comp _ ((castEq_relabel_branch_left W _ Z).trans
          (castEq_branch (by simp) rfl))
          (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
            (CastEq.relabel_comp _ (CastEq.relabel_sum _ b' b')
              (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
                (CastEq.relabel_swapMid _ (by simp)))))))
      (.ax (.branch_branch (W ++ X) Y Z))

open Boundary in
/-- Each equation, with `V` added on the right of every tape, is an equation. -/
theorem TapeAxiom.relabel_monoRight (V : Mono S) {X Y : Tape T bool} {f g : X ⟶ Y}
    (h : TapeAxiom f g) :
    TapeEq ((relabelFunctor (monoRight V)).map f) ((relabelFunctor (monoRight V)).map g) := by
  cases h with
  | diagram_id a =>
    refine TapeEq.of_castEq ?_ (CastEq.relabel_id _ (by simp)) (.ax (.diagram_id (a ++ V)))
    exact (castEq_relabel_ofDiagram_right V _).trans
      (.of_eq (congrArg (ofDiagram (a := a ++ V) (b := a ++ V)) (id_whiskerRight _ _)))
  | diagram_comp h k =>
    refine TapeEq.of_castEq ?_ (CastEq.relabel_comp _ (castEq_relabel_ofDiagram_right V h)
      (castEq_relabel_ofDiagram_right V k)) (.ax (.diagram_comp (h ▷ Boundary.of V)
        (k ▷ Boundary.of V)))
    exact (castEq_relabel_ofDiagram_right V _).trans
      (.of_eq (congrArg (ofDiagram (a := _ ++ V) (b := _ ++ V)) (comp_whiskerRight _ _ _)))
  | merge_diagram h =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_sum _ (castEq_relabel_ofDiagram_right V h)
        (castEq_relabel_ofDiagram_right V h)) (CastEq.relabel_mergeP _ (by simp)))
      (CastEq.relabel_comp _ (CastEq.relabel_mergeP _ (by simp))
        (castEq_relabel_ofDiagram_right V h))
      (.ax (.merge_diagram (h ▷ Boundary.of V)))
  | merge_branch X Y =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_sum _ (castEq_relabel_branch_right V X Y)
        (castEq_relabel_branch_right V X Y)) (CastEq.relabel_mergeP _ (by simp)))
      (CastEq.relabel_comp _ (CastEq.relabel_mergeP _ (by simp))
        (castEq_relabel_branch_right V X Y))
      (.ax (.merge_branch X (Y ++ V)))
  | zero_diagram h =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_zeroP _ (by simp))
        (castEq_relabel_ofDiagram_right V h))
      (CastEq.relabel_zeroP _ (by simp))
      (.ax (.zero_diagram (h ▷ Boundary.of V)))
  | zero_branch X Y =>
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (CastEq.relabel_zeroP _ (by simp))
        (castEq_relabel_branch_right V X Y))
      (CastEq.relabel_zeroP _ (by simp))
      (.ax (.zero_branch X (Y ++ V)))
  | branch_left X X' Y h =>
    have e : ∀ Y : Mono S, CastEq ((relabelFunctor (monoRight (bool := bool) V)).map
        (ofDiagram (a := X ++ Y) (b := X' ++ Y) (h ▷ Boundary.of Y)))
        (ofDiagram (a := X ++ (Y ++ V)) (b := X' ++ (Y ++ V)) (h ▷ Boundary.of (Y ++ V))) :=
      fun Y => (castEq_relabel_ofDiagram_right V _).trans (castEq_ofDiagram
        (List.append_assoc ..) (List.append_assoc ..) (whiskerRight_tensor_eq h Y V))
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (castEq_relabel_branch_right V X Y)
        (CastEq.relabel_sum _ (e Y) (e Y)))
      (CastEq.relabel_comp _ (e (bool :: Y)) (castEq_relabel_branch_right V X' Y))
      (.ax (.branch_left X X' (Y ++ V) h))
  | branch_right X Y Y' k =>
    have e : CastEq ((relabelFunctor (monoRight (bool := bool) V)).map
        (ofDiagram (a := X ++ Y) (b := X ++ Y') (Boundary.of X ◁ k)))
        (ofDiagram (a := X ++ (Y ++ V)) (b := X ++ (Y' ++ V))
          (Boundary.of X ◁ k ▷ Boundary.of V)) :=
      (castEq_relabel_ofDiagram_right V _).trans (castEq_ofDiagram
        (List.append_assoc ..) (List.append_assoc ..) (whisker_assoc_eq' X k V))
    have e' : CastEq ((relabelFunctor (monoRight (bool := bool) V)).map
        (ofDiagram (a := X ++ bool :: Y) (b := X ++ bool :: Y')
          (Boundary.of X ◁ Boundary.of [bool] ◁ k)))
        (ofDiagram (a := X ++ bool :: (Y ++ V)) (b := X ++ bool :: (Y' ++ V))
          (Boundary.of X ◁ Boundary.of [bool] ◁ k ▷ Boundary.of V)) :=
      ((castEq_relabel_ofDiagram_right V _).trans (castEq_ofDiagram
        (List.append_assoc ..) (List.append_assoc ..)
        (whisker_assoc_eq' X (Boundary.of [bool] ◁ k) V))).trans
        (castEq_ofDiagram (congrArg (X ++ ·) (List.append_assoc [bool] Y V))
          (congrArg (X ++ ·) (List.append_assoc [bool] Y' V))
          (whiskerLeft_eq_of_eq X (List.append_assoc [bool] Y V)
          (List.append_assoc [bool] Y' V) (whisker_assoc_eq' [bool] k V)))
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ (castEq_relabel_branch_right V X Y) (CastEq.relabel_sum _ e e))
      (CastEq.relabel_comp _ e' (castEq_relabel_branch_right V X Y'))
      (.ax (.branch_right X (Y ++ V) (Y' ++ V) (k ▷ Boundary.of V)))
  | branch_branch X Y Z =>
    have b := castEq_relabel_branch_right (T := T) (bool := bool) V (X ++ Y) Z
    have b' := (castEq_relabel_branch_right (T := T) (bool := bool) V X (Y ++ Z)).trans
      (castEq_branch rfl (List.append_assoc ..))
    exact TapeEq.of_castEq
      (CastEq.relabel_comp _ ((castEq_relabel_branch_right V X _).trans
          (castEq_branch rfl (by simp)))
        (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
          (CastEq.relabel_sum _ b b)))
      (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
        (CastEq.relabel_comp _ (castEq_relabel_branch_right V _ Z)
          (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
            (CastEq.relabel_comp _ (CastEq.relabel_sum _ b' b')
              (CastEq.relabel_comp _ (CastEq.relabel_eqToHom _ (by simp))
                (CastEq.relabel_swapMid _ (by simp)))))))
      (.ax (.branch_branch X Y (Z ++ V)))

end closure

/-! ### Whiskering respects the equations -/

section whiskering

variable {a b : Poly S}

/-- Relabelling along a morphism that sends equations to equations respects all equalities. -/
theorem TapeEq.relabel (φ : Theory.Hom (tapeTheory T bool) (tapeTheory T bool))
    (hφ : ∀ ⦃X Y : Tape T bool⦄ {f g : X ⟶ Y}, TapeAxiom f g →
      TapeEq ((relabelFunctor φ).map f) ((relabelFunctor φ).map g))
    {X Y : Tape T bool} {f g : X ⟶ Y} (h : TapeEq f g) :
    TapeEq ((relabelFunctor φ).map f) ((relabelFunctor φ).map g) := by
  induction h with
  | ax h => exact hφ h
  | refl f => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih ih' => exact ih.trans ih'
  | comp _ _ ih ih' =>
    rw [Functor.map_comp, Functor.map_comp]
    exact ih.comp ih'
  | sum _ _ ih ih' =>
    exact TapeEq.of_castEq (castEq_relabel_sum φ _ _) (castEq_relabel_sum φ _ _) (ih.sum ih')

theorem whiskerLeftFunctor_nil_map (f g : ob a ⟶ ob b) :
    (whiskerLeftFunctor []).map f = (whiskerLeftFunctor []).map g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  induction f using Boundary.hom_induction with | h F => ?_
  induction g using Boundary.hom_induction with | h G => ?_
  refine WideSubcategory.hom_ext (h := Quotient.sound (equiv_of_bijective
    { fV := fun p => p.1.elim0
      fE := fun p => p.1.elim0
      vlabel_fV := fun p => p.1.elim0
      elabel_fE := fun p => p.1.elim0
      src_fE := fun p => p.1.elim0
      tgt_fE := fun p => p.1.elim0 }
    ⟨fun p => p.1.elim0, fun q => q.1.elim0⟩ ⟨fun p => p.1.elim0, fun q => q.1.elim0⟩
    ?_ ?_)) <;> simp [leftMul] <;> rfl

theorem whiskerRightFunctor_nil_map (f g : ob a ⟶ ob b) :
    (whiskerRightFunctor []).map f = (whiskerRightFunctor []).map g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  induction f using Boundary.hom_induction with | h F => ?_
  induction g using Boundary.hom_induction with | h G => ?_
  refine WideSubcategory.hom_ext (h := Quotient.sound (equiv_of_bijective
    { fV := fun p => p.2.elim0
      fE := fun p => p.2.elim0
      vlabel_fV := fun p => p.2.elim0
      elabel_fE := fun p => p.2.elim0
      src_fE := fun p => p.2.elim0
      tgt_fE := fun p => p.2.elim0 }
    ⟨fun p => p.2.elim0, fun q => q.2.elim0⟩ ⟨fun p => p.2.elim0, fun q => q.2.elim0⟩
    ?_ ?_)) <;> simp [rightMul] <;> rfl

/-- Whiskering by `W :: A` is the sum of the whiskerings by `W` and by `A`. -/
theorem castEq_whiskerLeft_cons (W : Mono S) (A : Poly S) (f : ob a ⟶ ob b) :
    CastEq ((whiskerLeftFunctor (W :: A)).map f)
      (sum ((whiskerLeftFunctor [W]).map f) ((whiskerLeftFunctor A).map f)) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact (castEq_homOf' (tensor (leftMul [W] F) (leftMul A F)) (leftMul (W :: A) F) rfl rfl
    (append_mul [W] A a) (append_mul [W] A b) (tensor_leftMul F [W] A)).symm

/-- Whiskering by `Z :: C` is the sum of the whiskerings by `Z` and by `C`, up to the left
distributor. -/
theorem whiskerRightFunctor_cons_comp (Z : Mono S) (C : Poly S) (f : ob a ⟶ ob b) :
    (whiskerRightFunctor (Z :: C)).map f ≫ ofFn (distFn b [Z] C) (distFn_typed b [Z] C) =
      ofFn (distFn a [Z] C) (distFn_typed a [Z] C) ≫
        sum ((whiskerRightFunctor [Z]).map f) ((whiskerRightFunctor C).map f) := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  exact WideSubcategory.hom_ext (h := Quotient.sound (rightMul_append [Z] C F))

/-- The tape diagram of a bijection has an inverse. -/
theorem exists_ofFn_inv {A B : Poly S} {f : Fin A.length → Fin B.length}
    (hf : ∀ i, B[f i] = A[i]) (hb : Function.Bijective f) :
    ∃ (g : Fin B.length → Fin A.length) (hg : ∀ j, A[g j] = B[j]),
      ofFn (T := T) (bool := bool) f hf ≫ ofFn g hg = 𝟙 (ob A) := by
  let e := Equiv.ofBijective f hb
  have hg : ∀ j, A[e.symm j] = B[j] := fun j => by
    rw [← hf (e.symm j)]
    exact congrArg (B[·]) (e.apply_symm_apply j)
  refine ⟨e.symm, hg, ?_⟩
  rw [ofFn_comp_ofFn, id_eq_ofFn]
  exact ofFn_congr _ _ fun i => e.symm_apply_apply i

theorem TapeEq.of_eq {X Y : Tape T bool} {f g f' g' : X ⟶ Y} (hf : f = f') (hg : g = g')
    (h : TapeEq f' g') : TapeEq f g := hf ▸ hg ▸ h

theorem TapeEq.cancel_right {X Y Z : Tape T bool} {f g : X ⟶ Y} {d : Y ⟶ Z} {e : Z ⟶ Y}
    (hde : d ≫ e = 𝟙 Y) (h : TapeEq (f ≫ d) (g ≫ d)) : TapeEq f g := by
  have := h.comp (.refl e)
  simpa only [Category.assoc, hde, Category.comp_id] using this

/-- Whiskering on the left respects the equations. -/
theorem TapeEq.whiskerLeft (A : Poly S) {f g : ob a ⟶ ob b} (h : TapeEq f g) :
    TapeEq ((whiskerLeftFunctor A).map f) ((whiskerLeftFunctor A).map g) := by
  induction A with
  | nil =>
    rw [whiskerLeftFunctor_nil_map f g]
    exact .refl _
  | cons W A ih =>
    exact TapeEq.of_castEq (castEq_whiskerLeft_cons W A f) (castEq_whiskerLeft_cons W A g)
      (TapeEq.sum (TapeEq.of_castEq (castEq_whiskerLeft_single W f)
        (castEq_whiskerLeft_single W g)
        (h.relabel _ fun _ _ _ _ h => h.relabel_monoLeft W)) ih)

/-- Whiskering on the right respects the equations. -/
theorem TapeEq.whiskerRight (C : Poly S) {f g : ob a ⟶ ob b} (h : TapeEq f g) :
    TapeEq ((whiskerRightFunctor C).map f) ((whiskerRightFunctor C).map g) := by
  induction C with
  | nil =>
    rw [whiskerRightFunctor_nil_map f g]
    exact .refl _
  | cons Z C ih =>
    have hZ : TapeEq ((whiskerRightFunctor [Z]).map f) ((whiskerRightFunctor [Z]).map g) :=
      TapeEq.of_castEq (castEq_whiskerRight_single Z f) (castEq_whiskerRight_single Z g)
        (h.relabel _ fun _ _ _ _ h => h.relabel_monoRight Z)
    obtain ⟨_, _, hde⟩ := exists_ofFn_inv (T := T) (bool := bool) (distFn_typed b [Z] C)
      (bijective_distFn b [Z] C)
    refine TapeEq.cancel_right hde ?_
    have := TapeEq.comp
      (TapeEq.refl (ofFn (T := T) (bool := bool) (distFn a [Z] C) (distFn_typed a [Z] C)))
      (TapeEq.sum hZ ih)
    exact TapeEq.of_eq (whiskerRightFunctor_cons_comp Z C f)
      (whiskerRightFunctor_cons_comp Z C g) this

end whiskering

end Tape

/-- Tape diagrams over `T` with Boolean sort `bool`, up to the equations `Tape.TapeEq`. -/
abbrev TapeDiagram (T : Theory S Op) (bool : S) :=
  CategoryTheory.Quotient (Tape.TapeEq (T := T) (bool := bool))

namespace TapeDiagram

variable {T : Theory S Op} {bool : S}

instance : Category (TapeDiagram T bool) := CategoryTheory.Quotient.category _

open Tape

/-- The polynomial `A`, as a tape diagram object. -/
abbrev of (A : Poly S) : TapeDiagram T bool := ⟨Tape.of A⟩

/-- The tape diagram class of a tape diagram. -/
abbrev mk {A B : Poly S} (f : Tape.of (T := T) (bool := bool) A ⟶ Tape.of B) :
    of (T := T) (bool := bool) A ⟶ of B :=
  (CategoryTheory.Quotient.functor _).map f

/-- Whiskering by `A` on the left, on tape diagrams up to the equations. -/
def whiskerLeft (A : Poly S) : TapeDiagram T bool ⥤ TapeDiagram T bool :=
  CategoryTheory.Quotient.lift _
    (whiskerLeftFunctor A ⋙ CategoryTheory.Quotient.functor (TapeEq (T := T) (bool := bool)))
    fun X Y _ _ h => CategoryTheory.Quotient.sound _
      (TapeEq.whiskerLeft (a := X.obj.mono) (b := Y.obj.mono) A h)

/-- Whiskering by `C` on the right, on tape diagrams up to the equations. -/
def whiskerRight (C : Poly S) : TapeDiagram T bool ⥤ TapeDiagram T bool :=
  CategoryTheory.Quotient.lift _
    (whiskerRightFunctor C ⋙ CategoryTheory.Quotient.functor (TapeEq (T := T) (bool := bool)))
    fun X Y _ _ h => CategoryTheory.Quotient.sound _
      (TapeEq.whiskerRight (a := X.obj.mono) (b := Y.obj.mono) C h)

theorem whiskerLeft_map_mk (A : Poly S) {B B' : Poly S}
    (f : Tape.of (T := T) (bool := bool) B ⟶ Tape.of B') :
    (whiskerLeft A).map (mk f) = mk ((whiskerLeftFunctor A).map f) := rfl

theorem whiskerRight_map_mk (C : Poly S) {B B' : Poly S}
    (f : Tape.of (T := T) (bool := bool) B ⟶ Tape.of B') :
    (whiskerRight C).map (mk f) = mk ((whiskerRightFunctor C).map f) := rfl

end TapeDiagram

end Dataflow
