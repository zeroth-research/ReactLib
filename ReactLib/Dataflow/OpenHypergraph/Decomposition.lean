/-
Every right-monogamous acyclic open hypergraph is built from generators.

The generators are the identities, the symmetries, merging, its unit and the boxes of the
operations. Composites and tensor products of right-monogamous acyclic open hypergraphs are
right-monogamous and acyclic, and conversely every right-monogamous acyclic open hypergraph is
isomorphic to one built from the generators by composition and tensor product. This gives an
induction principle, `rightMonogamous_acyclic_induction`: a property of open hypergraphs that is
invariant under isomorphism, holds for the generators and is closed under composition and tensor
product holds for every right-monogamous acyclic open hypergraph.

The proof has two steps.
* Without hyperedges, a right-monogamous open hypergraph lists every vertex exactly once among
  its outputs: it is a function from the positions of its inputs to those of its outputs
  (`ofFn`), and every such function is built from units, merges and symmetries.
* Otherwise, some hyperedge is last: none of its targets is read. By right-monogamy its targets
  are outputs and its sources are read by it alone. Removing it leaves a right-monogamous
  acyclic open hypergraph with one hyperedge fewer, whose outputs also list the sources of the
  removed hyperedge, followed by that hyperedge alone.
-/
import Mathlib.SetTheory.Cardinal.NatCard
import Dataflow.OpenHypergraph.Relabel

namespace Dataflow

open CategoryTheory Hypergraph

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

namespace Hypergraph

/-! ### A last hyperedge -/

variable {G : Hypergraph T}

/-- The hyperedge `e'` reads a target of `e`. -/
def Follows (G : Hypergraph T) (e e' : G.E) : Prop := ∃ v, v ∈ G.tgt e ∧ v ∈ G.src e'

theorem transGen_follows {e e' : G.E} (h : Relation.TransGen G.Follows e e') :
    ∀ v ∈ G.src e, ∀ y ∈ G.tgt e', Relation.TransGen G.Adj v y := by
  induction h with
  | single h =>
    obtain ⟨w, hw, hw'⟩ := h
    intro v hv y hy
    exact .tail (.single ⟨_, hv, hw⟩) ⟨_, hw', hy⟩
  | tail _ h ih =>
    obtain ⟨w, hw, hw'⟩ := h
    intro v hv y hy
    exact .tail (ih v hv w hw) ⟨_, hw', hy⟩

theorem Acyclic.not_transGen_follows (hG : G.Acyclic) (e : G.E) :
    ¬ Relation.TransGen G.Follows e e := fun h => by
  obtain ⟨e₁, ⟨w, hw, hw₁⟩, h'⟩ := Relation.TransGen.head'_iff.1 h
  rcases Relation.reflTransGen_iff_eq_or_transGen.1 h' with rfl | h'
  · exact hG w (.single ⟨_, hw₁, hw⟩)
  · exact hG w (transGen_follows h' w hw₁ w hw)

/-- An acyclic hypergraph with a hyperedge has a last one: none of its targets is read. -/
theorem Acyclic.exists_last (hG : G.Acyclic) [Nonempty G.E] :
    ∃ e, ∀ e', ∀ v ∈ G.tgt e, v ∉ G.src e' := by
  let r : G.E → G.E → Prop := fun x y => Relation.TransGen G.Follows y x
  have : IsTrans G.E r := ⟨fun _ _ _ hab hbc => hbc.trans hab⟩
  have : Std.Irrefl r := ⟨fun x => hG.not_transGen_follows x⟩
  obtain ⟨e, -, he⟩ :=
    (Finite.wellFounded_of_trans_of_irrefl r).has_min Set.univ Set.univ_nonempty
  exact ⟨e, fun e' v hv hv' => he e' trivial (.single ⟨v, hv, hv'⟩)⟩

/-- Two occurrences of a vertex of degree one are the same. -/
theorem degree_eq_one_unique {V E : Type} [Finite E] {l : E → List V} {v : V}
    (h : degree l v = 1) {e e' : E} {i : Fin (l e).length} {i' : Fin (l e').length}
    (hi : (l e)[i] = v) (hi' : (l e')[i'] = v) : e = e' ∧ (i : ℕ) = i' := by
  have := (Nat.card_eq_one_iff_unique.1 h).1
  obtain ⟨rfl, h₂⟩ := Sigma.mk.inj_iff.1
    (Subsingleton.elim (α := Incidence l v) ⟨e, i, hi⟩ ⟨e', i', hi'⟩)
  exact ⟨rfl, congrArg (fun x => x.1.val) (eq_of_heq h₂)⟩

/-! ### Removing a hyperedge -/

/-- The sources of a hyperedge are as many as the inputs of its operation. -/
theorem length_src (G : Hypergraph T) (e : G.E) :
    (G.src e).length = (T.dom (G.elabel e)).length := by
  rw [← G.src_typed e, List.length_map]

/-- `G` without the hyperedge `e`. -/
abbrev erase (G : Hypergraph T) (e : G.E) : Hypergraph T where
  V := G.V
  E := {e' // e' ≠ e}
  vlabel := G.vlabel
  elabel e' := G.elabel e'
  src e' := G.src e'
  tgt e' := G.tgt e'
  src_typed e' := G.src_typed e'
  tgt_typed e' := G.tgt_typed e'

/-- The inclusion of `G` without `e` into `G`. -/
def eraseι (G : Hypergraph T) (e : G.E) : G.erase e ⟶ G where
  fV v := v
  fE e' := e'.1
  vlabel_fV _ := rfl
  elabel_fE _ := rfl
  src_fE _ := (List.map_id' _).symm
  tgt_fE _ := (List.map_id' _).symm

end Hypergraph

namespace OpenHypergraph

variable {a b c a' b' : Mono S}

/-! ### Discrete open hypergraphs as functions -/

/-- The discrete open hypergraph `a → b` with a vertex for each output, in order, whose `i`-th
input is its `f i`-th output. -/
abbrev ofFn (f : Fin a.length → Fin b.length) (hf : ∀ i, b[f i] = a[i]) : OpenHypergraph T a b :=
  ofDiscrete (Fin b.length) (b[·]) ((List.finRange a.length).map f) (List.finRange b.length)
    (List.ext_getElem (by simp) (fun i _ _ => by simpa using hf ⟨i, by simpa using ‹_›⟩))
    (by simp)

section ofFn

variable (f : Fin a.length → Fin b.length) (hf : ∀ i, b[f i] = a[i])

theorem rightIso_ofFn : (ofFn (T := T) f hf).RightIso :=
  ⟨⟨fun e => e.elim⟩, List.nodup_finRange _, List.mem_finRange⟩

theorem rightMonogamous_ofFn : (ofFn (T := T) f hf).RightMonogamous :=
  (rightIso_ofFn f hf).rightMonogamous

theorem acyclic_ofFn : (ofFn (T := T) f hf).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _

theorem _root_.Dataflow.OpenHypergraph.equiv_of_eq {F G : OpenHypergraph T a b} (h : F = G) :
    F ≈ G :=
  h ▸ Setoid.refl F

theorem ofFn_congr {g : Fin a.length → Fin b.length} (hg : ∀ i, b[g i] = a[i])
    (h : ∀ i, f i = g i) : ofFn (T := T) f hf = ofFn g hg := by
  obtain rfl : f = g := funext h
  rfl

/-- Composing functions composes them. -/
theorem compose_ofFn (g : Fin b.length → Fin c.length) (hg : ∀ i, c[g i] = b[i]) :
    compose (ofFn (T := T) f hf) (ofFn g hg) ≈
      ofFn (fun i => g (f i)) (fun i => (hg _).trans (hf i)) :=
  Setoid.trans (composeRightIsoIso _ _ (rightIso_ofFn f hf) g rfl).equiv
    ⟨⟨CategoryTheory.Iso.refl _, by simp [composeRightIso, List.map_map, Function.comp_def],
      by simp [composeRightIso]⟩⟩

end ofFn

/-- Every position of `a ++ a'` is a position of `a` or one of `a'`. -/
theorem append_cases (i : Fin (a ++ a').length) :
    (∃ j, i = appendL a a' j) ∨ ∃ j, i = appendR a a' j := by
  by_cases h : (i : ℕ) < a.length
  · exact .inl ⟨⟨i, h⟩, rfl⟩
  · refine .inr ⟨⟨i - a.length, ?_⟩, Fin.ext ?_⟩
    · have := i.isLt
      simp at this
      omega
    · simp [appendR]
      omega

theorem appendL_injective (a a' : Mono S) : Function.Injective (appendL a a') :=
  fun _ _ h => Fin.ext (by simpa [appendL] using congrArg Fin.val h)

theorem appendR_injective (a a' : Mono S) : Function.Injective (appendR a a') :=
  fun _ _ h => Fin.ext (by simpa [appendR] using congrArg Fin.val h)

theorem appendL_ne_appendR (i : Fin a.length) (j : Fin a'.length) :
    appendL a a' i ≠ appendR a a' j := fun h => by
  have := congrArg Fin.val h
  simp [appendL, appendR] at this
  omega

theorem getElem_appendL (a a' : Mono S) (i : Fin a.length) : (a ++ a')[appendL a a' i] = a[i] := by
  simp [appendL, List.getElem_append_left]

theorem getElem_appendR (a a' : Mono S) (i : Fin a'.length) :
    (a ++ a')[appendR a a' i] = a'[i] := by
  simp [appendR, List.getElem_append_right]

/-- Positions of `a` and of `a'`, as positions of `a ++ a'`: a bijection. -/
theorem bijective_appendElim (a a' : Mono S) :
    Function.Bijective (Sum.elim (appendL a a') (appendR a a')) := by
  constructor
  · rintro (i | i) (j | j) h
    · exact congrArg _ (appendL_injective a a' h)
    · exact absurd h (appendL_ne_appendR i j)
    · exact absurd h.symm (appendL_ne_appendR j i)
    · exact congrArg _ (appendR_injective a a' h)
  · intro i
    rcases append_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact ⟨.inl j, rfl⟩
    · exact ⟨.inr j, rfl⟩

/-- The function on the positions of `a ++ a'` that acts as `f` on those of `a` and as `g` on
those of `a'`. -/
def sumFn (f : Fin a.length → Fin b.length) (g : Fin a'.length → Fin b'.length)
    (i : Fin (a ++ a').length) : Fin (b ++ b').length :=
  if h : (i : ℕ) < a.length then appendL b b' (f ⟨i, h⟩)
  else appendR b b' (g ⟨i - a.length, by have := i.isLt; simp at this; omega⟩)

section sumFn

variable (f : Fin a.length → Fin b.length) (g : Fin a'.length → Fin b'.length)

@[simp] theorem sumFn_appendL (i : Fin a.length) :
    sumFn f g (appendL a a' i) = appendL b b' (f i) := by
  simp [sumFn, appendL]

@[simp] theorem sumFn_appendR (i : Fin a'.length) :
    sumFn f g (appendR a a' i) = appendR b b' (g i) := by
  simp [sumFn, appendR]

theorem sumFn_typed (hf : ∀ i, b[f i] = a[i]) (hg : ∀ i, b'[g i] = a'[i])
    (i : Fin (a ++ a').length) :
    (b ++ b')[sumFn f g i] = (a ++ a')[i] := by
  rcases append_cases i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · refine (congrArg (fun k : Fin (b ++ b').length => (b ++ b')[k]) (sumFn_appendL f g j)).trans ?_
    rw [getElem_appendL, getElem_appendL, hf]
  · refine (congrArg (fun k : Fin (b ++ b').length => (b ++ b')[k]) (sumFn_appendR f g j)).trans ?_
    rw [getElem_appendR, getElem_appendR, hg]

/-- The tensor product of functions is their sum. -/
theorem tensor_ofFn (hf : ∀ i, b[f i] = a[i]) (hg : ∀ i, b'[g i] = a'[i]) :
    tensor (ofFn (T := T) f hf) (ofFn g hg) ≈ ofFn (sumFn f g) (sumFn_typed f g hf hg) :=
  equiv_of_bijective
    { fV := Sum.elim (appendL b b') (appendR b b')
      fE := fun e => by rcases e with e | e <;> exact e.elim
      vlabel_fV := by
        rintro (i | i)
        · exact getElem_appendL b b' i
        · exact getElem_appendR b b' i
      elabel_fE := fun e => by rcases e with e | e <;> exact e.elim
      src_fE := fun e => by rcases e with e | e <;> exact e.elim
      tgt_fE := fun e => by rcases e with e | e <;> exact e.elim }
    (bijective_appendElim b b')
    ⟨fun e => by rcases e with e | e <;> exact e.elim, fun e => e.elim⟩
    (by
      show (((List.finRange a.length).map f).map Sum.inl ++
        ((List.finRange a'.length).map g).map Sum.inr).map _ = _
      simp [finRange_append, List.map_map, Function.comp_def])
    (by
      show ((List.finRange b.length).map Sum.inl ++
        (List.finRange b'.length).map Sum.inr).map _ = _
      simp [finRange_append, List.map_map, Function.comp_def])

end sumFn

/-! ### The generators as functions -/

theorem id_equiv_ofFn (a : Mono S) : id (T := T) a ≈ ofFn (fun i => i) (fun _ => rfl) :=
  ⟨⟨CategoryTheory.Iso.refl _, by simp, by simp⟩⟩

theorem fin_one_eq {s : S} (i : Fin [s].length) : i = 0 :=
  Fin.ext (Nat.lt_one_iff.1 i.isLt)

theorem merge_equiv_ofFn (s : S) :
    merge (T := T) s ≈ ofFn (a := [s, s]) (b := [s]) (fun _ => 0)
      (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) :=
  equiv_of_bijective
    { fV := fun _ => 0
      fE := fun e => e.elim
      vlabel_fV := fun _ => rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    ⟨fun _ _ _ => rfl, fun i => ⟨(), (fin_one_eq i).symm⟩⟩ ⟨fun e => e.elim, fun e => e.elim⟩
    rfl rfl

theorem unit_equiv_ofFn (s : S) :
    unit (T := T) s ≈ ofFn (a := []) (b := [s]) Fin.elim0 (fun i => i.elim0) :=
  equiv_of_bijective
    { fV := fun _ => 0
      fE := fun e => e.elim
      vlabel_fV := fun _ => rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    ⟨fun _ _ _ => rfl, fun i => ⟨(), (fin_one_eq i).symm⟩⟩ ⟨fun e => e.elim, fun e => e.elim⟩
    rfl rfl

/-- The exchange of two positions. -/
def swapFn : Fin 2 → Fin 2
  | 0 => 1
  | 1 => 0

theorem swapFn_val (i : Fin 2) : (swapFn i : ℕ) = 1 - i := by
  match i with
  | 0 => rfl
  | 1 => rfl

theorem swap_equiv_ofFn (s t : S) :
    swap (T := T) [s] [t] ≈
      ofFn (a := [s, t]) (b := [t, s]) swapFn
        (fun i => match i with | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl) :=
  equiv_of_bijective
    { fV := Sum.elim (fun _ => 1) (fun _ => 0)
      fE := fun e => e.elim
      vlabel_fV := by rintro (i | i) <;> rw [fin_one_eq i] <;> rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    ⟨(by
      rintro (i | i) (j | j) h
      · rw [fin_one_eq i, fin_one_eq j]
      · exact absurd (congrArg Fin.val h) (by simp)
      · exact absurd (congrArg Fin.val h) (by simp)
      · rw [fin_one_eq i, fin_one_eq j]),
     fun i => match i with
      | ⟨0, _⟩ => ⟨.inr 0, rfl⟩
      | ⟨1, _⟩ => ⟨.inl 0, rfl⟩⟩
    ⟨fun e => e.elim, fun e => e.elim⟩ rfl rfl

/-! ### Properties closed under the operations -/

/-- A property of open hypergraphs that is invariant under isomorphism, holds for the generators,
and is closed under composition and tensor products of right-monogamous acyclic open
hypergraphs. -/
structure Closed (P : ∀ {a b : Mono S}, OpenHypergraph T a b → Prop) : Prop where
  equiv : ∀ {a b : Mono S} {F G : OpenHypergraph T a b}, F ≈ G → P F → P G
  id : ∀ a, P (id (T := T) a)
  swap : ∀ s t : S, P (swap (T := T) [s] [t])
  merge : ∀ s, P (merge (T := T) s)
  unit : ∀ s, P (unit (T := T) s)
  box : ∀ o, P (box (T := T) o)
  compose : ∀ {a b c : Mono S} {F : OpenHypergraph T a b} {G : OpenHypergraph T b c},
    F.RightMonogamous → F.Acyclic → G.RightMonogamous → G.Acyclic → P F → P G →
      P (compose F G)
  tensor : ∀ {a b a' b' : Mono S} {F : OpenHypergraph T a b} {G : OpenHypergraph T a' b'},
    F.RightMonogamous → F.Acyclic → G.RightMonogamous → G.Acyclic → P F → P G →
      P (tensor F G)

/-- `j`, then the positions themselves, one lower: the first position is merged into `j`. -/
def consFn {n : ℕ} (j : Fin n) : Fin (n + 1) → Fin n := Fin.cons j fun i => i

theorem consFn_val {n : ℕ} (j : Fin n) (i : Fin (n + 1)) :
    (consFn j i : ℕ) = if (i : ℕ) = 0 then (j : ℕ) else i - 1 := by
  refine Fin.cases ?_ (fun k => ?_) i <;> simp [consFn]

theorem consFn_typed {s : S} {b : Mono S} {j : Fin b.length} (hj : b[j] = s) :
    ∀ i : Fin (s :: b).length, b[consFn j i] = (s :: b)[i] := fun i =>
  Fin.cases (by simpa [consFn] using hj) (fun k => by simp [consFn]) i

/-- Exchanging the first two wires, then merging the second into the `k`-th of the rest, merges
the first into the `k + 1`-th. -/
theorem sumFn_swap_consFn (s t : S) (b : Mono S) (k : Fin b.length) (i : Fin (s :: t :: b).length) :
    sumFn (a := [t]) (b := [t]) (a' := s :: b) (b' := b) (fun i => i) (consFn k)
      (sumFn (a := [s, t]) (b := [t, s]) (a' := b) (b' := b) swapFn (fun i => i) i) =
    consFn k.succ i := by
  match i with
  | ⟨0, h⟩ =>
    apply Fin.ext
    rw [consFn_val]
    conv_lhs =>
      rw [show (⟨0, h⟩ : Fin ([s, t] ++ b).length) = appendL [s, t] b 0 from rfl, sumFn_appendL,
        show appendL [t, s] b (swapFn 0) = appendR [t] (s :: b) 0 from rfl, sumFn_appendR]
    simp [appendR, consFn_val]
    omega
  | ⟨1, h⟩ =>
    rw [show (⟨1, h⟩ : Fin ([s, t] ++ b).length) = appendL [s, t] b 1 from rfl, sumFn_appendL,
      show appendL [t, s] b (swapFn 1) = appendL [t] (s :: b) 0 from rfl, sumFn_appendL]
    exact Fin.ext (by simp [appendL, consFn_val])
  | ⟨m + 2, h⟩ =>
    have hm : m < b.length := by simp at h; omega
    apply Fin.ext
    rw [consFn_val]
    conv_lhs =>
      rw [show (⟨m + 2, h⟩ : Fin ([s, t] ++ b).length) = appendR [s, t] b ⟨m, hm⟩ from
          Fin.ext (by simp [appendR]; omega), sumFn_appendR,
        show appendR [t, s] b ⟨m, hm⟩ = appendR [t] (s :: b) ⟨m + 1, by simpa using hm⟩ from
          Fin.ext (by simp [appendR]; omega), sumFn_appendR]
    simp [appendR, consFn_val]
    omega

/-- Keeping the first wire and applying `f` to the others, then merging the first wire into
`f 0`, is `f`. -/
theorem consFn_sumFn (s : S) (a b : Mono S) (f : Fin (s :: a).length → Fin b.length)
    (i : Fin (s :: a).length) :
    consFn (f 0) (sumFn (a := [s]) (b := [s]) (a' := a) (b' := b) (fun i => i)
      (fun i => f i.succ) i) = f i := by
  match i with
  | ⟨0, h⟩ =>
    apply Fin.ext
    conv_lhs => rw [show (⟨0, h⟩ : Fin ([s] ++ a).length) = appendL [s] a 0 from rfl, sumFn_appendL]
    rw [consFn_val]
    simp [appendL]
  | ⟨m + 1, h⟩ =>
    have hm : m < a.length := by simp at h; omega
    apply Fin.ext
    conv_lhs =>
      rw [show (⟨m + 1, h⟩ : Fin ([s] ++ a).length) = appendR [s] a ⟨m, hm⟩ from
        Fin.ext (by simp [appendR]; omega), sumFn_appendR]
    rw [consFn_val]
    simp [appendR]

section closed

variable {P : ∀ {a b : Mono S}, OpenHypergraph T a b → Prop} (hP : Closed P)
include hP

/-- Merging the first wire into the `j`-th one is built from merges, symmetries and identities. -/
theorem Closed.ofFn_consFn : ∀ (b : Mono S) (s : S) (j : Fin b.length) (hj : b[j] = s),
    P (ofFn (T := T) (a := s :: b) (b := b) (consFn j) (consFn_typed hj))
  | [], _, j, _ => j.elim0
  | t :: b, s, j, hj => by
    refine Fin.cases (motive := fun j => ∀ hj : (t :: b)[j] = s,
      P (ofFn (T := T) (a := s :: t :: b) (b := t :: b) (consFn j) (consFn_typed hj)))
      ?_ ?_ j hj
    · intro hj
      obtain rfl : t = s := by simpa using hj
      refine hP.equiv (Setoid.trans (tensor_congr (merge_equiv_ofFn (T := T) t) (id_equiv_ofFn b))
        (Setoid.trans (tensor_ofFn _ _ _ _) (by
          rw [ofFn_congr _ _ (consFn_typed hj) (fun i => Fin.ext ?_)]
          rw [consFn_val]
          unfold sumFn
          simp only [List.length_cons, List.length_nil] at *
          split_ifs <;> simp [appendL, appendR] <;> omega))) ?_
      exact hP.tensor (rightMonogamous_merge t) (acyclic_merge t) (monogamous_id b).2
        (acyclic_id b) (hP.merge t) (hP.id b)
    · intro k hj
      have hk : b[k] = s := by simpa using hj
      have ih := Closed.ofFn_consFn b s k hk
      refine hP.equiv (G := ofFn (a := s :: t :: b) (b := t :: b) (consFn k.succ) (consFn_typed hj))
        (Setoid.trans (compose_congr
          (Setoid.trans (tensor_congr (swap_equiv_ofFn (T := T) s t) (id_equiv_ofFn b))
            (tensor_ofFn _ _ _ _))
          (Setoid.trans (tensor_congr (id_equiv_ofFn (T := T) [t])
            (Setoid.refl (ofFn (T := T) (a := s :: b) (b := b) (consFn k) (consFn_typed hk))))
            (tensor_ofFn _ _ _ _)))
          (Setoid.trans (compose_ofFn _ _ _ _) (by
            exact equiv_of_eq (ofFn_congr _ _ (consFn_typed hj) (sumFn_swap_consFn s t b k))))) ?_
      exact hP.compose
        ((monogamous_swap [s] [t]).2.tensor (monogamous_id b).2)
        ((acyclic_swap [s] [t]).tensor (acyclic_id b))
        ((monogamous_id [t]).2.tensor (rightMonogamous_ofFn _ _))
        ((acyclic_id [t]).tensor (acyclic_ofFn _ _))
        (hP.tensor (monogamous_swap [s] [t]).2 (acyclic_swap [s] [t]) (monogamous_id b).2
          (acyclic_id b) (hP.swap s t) (hP.id b))
        (hP.tensor (monogamous_id [t]).2 (acyclic_id [t]) (rightMonogamous_ofFn _ _)
          (acyclic_ofFn _ _) (hP.id [t]) ih)

/-- A discrete open hypergraph without inputs is a tensor product of units. -/
theorem Closed.ofFn_nil : ∀ (b : Mono S) (f : Fin ([] : Mono S).length → Fin b.length)
    (hf : ∀ i, b[f i] = ([] : Mono S)[i]), P (ofFn (T := T) f hf)
  | [], f, hf => hP.equiv (Setoid.trans (id_equiv_ofFn (T := T) [])
      (equiv_of_eq (ofFn_congr _ _ hf (fun i => i.elim0)))) (hP.id [])
  | s :: b, f, hf => by
    refine hP.equiv (Setoid.trans (tensor_congr (unit_equiv_ofFn (T := T) s)
      (Setoid.refl (ofFn (T := T) (a := []) (b := b) Fin.elim0 (fun i => i.elim0))))
      (Setoid.trans (tensor_ofFn _ _ _ _)
        (equiv_of_eq (ofFn_congr _ _ hf (fun i => i.elim0))))) ?_
    exact hP.tensor (rightMonogamous_unit s) (acyclic_unit s) (rightMonogamous_ofFn _ _)
      (acyclic_ofFn _ _) (hP.unit s) (Closed.ofFn_nil b Fin.elim0 (fun i => i.elim0))

/-- Every discrete open hypergraph whose outputs list each vertex once is built from units,
merges, symmetries and identities. -/
theorem Closed.ofFn : ∀ (a b : Mono S) (f : Fin a.length → Fin b.length)
    (hf : ∀ i, b[f i] = a[i]), P (ofFn (T := T) f hf)
  | [], b, f, hf => hP.ofFn_nil b f hf
  | s :: a, b, f, hf => by
    have h0 : b[f 0] = s := hf 0
    have hs : ∀ i : Fin a.length, b[f i.succ] = a[i] := fun i => hf i.succ
    refine hP.equiv (Setoid.trans (compose_congr
      (Setoid.trans (tensor_congr (id_equiv_ofFn (T := T) [s])
        (Setoid.refl (OpenHypergraph.ofFn (T := T) (fun i => f i.succ) hs))) (tensor_ofFn _ _ _ _))
      (Setoid.refl (OpenHypergraph.ofFn (T := T) (a := s :: b) (b := b) (consFn (f 0))
        (consFn_typed h0))))
      (Setoid.trans (compose_ofFn _ _ _ _)
        (equiv_of_eq (ofFn_congr _ _ hf (consFn_sumFn s a b f))))) ?_
    exact hP.compose ((monogamous_id [s]).2.tensor (rightMonogamous_ofFn _ _))
      ((acyclic_id [s]).tensor (acyclic_ofFn _ _)) (rightMonogamous_ofFn _ _) (acyclic_ofFn _ _)
      (hP.tensor (monogamous_id [s]).2 (acyclic_id [s]) (rightMonogamous_ofFn _ _)
        (acyclic_ofFn _ _) (hP.id [s]) (Closed.ofFn a b _ hs))
      (hP.ofFn_consFn b s (f 0) h0)

end closed

/-! ### Discrete right-monogamous open hypergraphs are functions -/

/-- An open hypergraph whose outputs list each vertex once, and which has no hyperedges, is a
function from the positions of its inputs to those of its outputs. -/
theorem RightIso.exists_equiv_ofFn {F : OpenHypergraph T a b} (h : F.RightIso) :
    ∃ (f : Fin a.length → Fin b.length) (hf : ∀ i, b[f i] = a[i]), ofFn (T := T) f hf ≈ F := by
  have hb : Function.Bijective F.legR.fV :=
    ⟨fun _ _ hij => Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).1 hij), h.exists_legR⟩
  let e := Equiv.ofBijective _ hb
  have he : ∀ v, F.legR.fV (e.symm v) = v := e.apply_symm_apply
  refine ⟨fun i => e.symm (F.legL.fV i), fun i => ?_, ?_⟩
  · exact (F.legR.vlabel_fV _).symm.trans
      ((congrArg F.graph.vlabel (he _)).trans (F.legL.vlabel_fV i))
  · have := h.isEmpty
    refine equiv_of_bijective
      { fV := F.legR.fV
        fE := fun e => e.elim
        vlabel_fV := F.legR.vlabel_fV
        elabel_fE := fun e => e.elim
        src_fE := fun e => e.elim
        tgt_fE := fun e => e.elim }
      hb ⟨fun e => e.elim, fun e => isEmptyElim e⟩ ?_ (map_finRange_legR F)
    show ((List.finRange a.length).map _).map F.legR.fV = F.inputs
    rw [List.map_map, ← map_finRange_legL F]
    exact List.map_congr_left (fun i _ => he _)

theorem Closed.rightIso {P : ∀ {a b : Mono S}, OpenHypergraph T a b → Prop} (hP : Closed P)
    {F : OpenHypergraph T a b} (h : F.RightIso) : P F := by
  obtain ⟨f, hf, he⟩ := h.exists_equiv_ofFn
  exact hP.equiv he (hP.ofFn a b f hf)

/-! ### A hyperedge at the end -/

theorem map_map₂ {α β γ : Type*} (l : List α) (f : α → β) (g : β → γ) (k : α → γ)
    (hk : ∀ x, g (f x) = k x) : (l.map f).map g = l.map k := by
  rw [List.map_map]
  exact List.map_congr_left (fun x _ => hk x)

theorem map_map₃ {α β γ δ : Type*} (l : List α) (f : α → β) (g : β → γ) (h : γ → δ)
    (k : α → δ) (hk : ∀ x, h (g (f x)) = k x) : ((l.map f).map g).map h = l.map k := by
  rw [List.map_map, List.map_map]
  exact List.map_congr_left (fun x _ => hk x)

theorem legR_tensor_appendL (F : OpenHypergraph T a b) (F' : OpenHypergraph T a' b')
    (j : Fin b.length) : (tensor F F').legR.fV (appendL b b' j) = .inl (F.legR.fV j) :=
  congrArg (fun m => m.fV j) (discreteInl_legR_tensor F F')

theorem legR_tensor_appendR (F : OpenHypergraph T a b) (F' : OpenHypergraph T a' b')
    (j : Fin b'.length) : (tensor F F').legR.fV (appendR b b' j) = .inr (F'.legR.fV j) :=
  congrArg (fun m => m.fV j) (discreteInr_legR_tensor F F')

theorem legR_id (j : Fin a.length) : (id (T := T) a).legR.fV j = j := by simp [legR]

theorem legR_box (o : Op) (k : Fin (T.cod o).length) : (box (T := T) o).legR.fV k = .inr k := by
  simp [legR, box, boxGraph]

theorem legL_ofFn (f : Fin a.length → Fin b.length) (hf : ∀ i, b[f i] = a[i])
    (i : Fin a.length) : (ofFn (T := T) f hf).legL.fV i = f i := by simp [legL]

section tail

variable (b : Mono S) (o : Op) (p : List (Fin b.length)) (hp : p.map (b[·]) = T.cod o)

include hp in
theorem length_tail : p.length = (T.cod o).length := by rw [← hp, List.length_map]

include hp in
theorem getElem_tail (k : Fin (T.cod o).length) :
    b[p[(k : ℕ)]'(by rw [length_tail b o p hp]; exact k.isLt)] = (T.cod o)[k] := by
  have := List.getElem_of_eq hp (i := k) (by simp [length_tail b o p hp])
  rw [List.getElem_map] at this
  exact this

/-- A list, as the list of its entries at the positions of a list of the same length. -/
theorem map_finRange_getElem {α β : Type*} (l : List α) {n : ℕ} (h : l.length = n) (f : α → β) :
    (List.finRange n).map (fun k : Fin n => f (l[(k : ℕ)]'(h ▸ k.isLt))) = l.map f := by
  subst h
  exact List.ext_getElem (by simp) (fun i _ _ => by
    rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
    rfl)

/-- The hypergraph of a hyperedge `o` whose sources are fresh vertices, and whose targets are
vertices of `b`, as `p` lists them. -/
abbrev tailGraph : Hypergraph T where
  V := Fin b.length ⊕ Fin (T.dom o).length
  E := Unit
  vlabel := Sum.elim (b[·]) ((T.dom o)[·])
  elabel _ := o
  src _ := (List.finRange _).map .inr
  tgt _ := p.map .inl
  src_typed _ := by simp [List.map_map, Function.comp_def]
  tgt_typed _ := by rw [List.map_map, ← hp]; rfl

/-- The wires `b`, and a hyperedge `o` whose targets are merged into them as `p` says. -/
def tail : OpenHypergraph T (b ++ T.dom o) b where
  graph := tailGraph b o p hp
  inputs := (List.finRange b.length).map .inl ++ (List.finRange (T.dom o).length).map .inr
  outputs := (List.finRange b.length).map .inl
  inputs_typed := by
    simp only [tailGraph, List.map_append, List.map_map]
    simp [Function.comp_def]
  outputs_typed := by
    simp only [tailGraph, List.map_map]
    simp [Function.comp_def]

/-- The positions of `b ++ cod o`, sent to `b`: those of `b` to themselves, those of `cod o` as
`p` says. -/
def tailFn (i : Fin (b ++ T.cod o).length) : Fin b.length :=
  if h : (i : ℕ) < b.length then ⟨i, h⟩
  else p[(i : ℕ) - b.length]'(by
    have := i.isLt
    simp at this
    rw [length_tail b o p hp]
    omega)

theorem tailFn_appendL (j : Fin b.length) : tailFn b o p hp (appendL b (T.cod o) j) = j := by
  simp [tailFn, appendL]

theorem tailFn_appendR (k : Fin (T.cod o).length) :
    tailFn b o p hp (appendR b (T.cod o) k) =
      p[(k : ℕ)]'(by rw [length_tail b o p hp]; exact k.isLt) := by
  simp [tailFn, appendR]

theorem tailFn_typed (i : Fin (b ++ T.cod o).length) :
    b[tailFn b o p hp i] = (b ++ T.cod o)[i] := by
  rcases append_cases i with ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact (congrArg (fun k : Fin b.length => b[k]) (tailFn_appendL b o p hp j)).trans
      (getElem_appendL b _ j).symm
  · rw [getElem_appendR, ← getElem_tail b o p hp k]
    exact congrArg (b[·]) (tailFn_appendR b o p hp k)

/-- The hyperedge, its sources and the targets of the box, sent to the tail. -/
def tailα : (tensor (id (T := T) b) (box o)).graph ⟶ (tail b o p hp).graph where
  fV := Sum.elim .inl (Sum.elim .inr
    (fun k => .inl (p[(k : ℕ)]'(by rw [length_tail b o p hp]; exact k.isLt))))
  fE := Sum.elim (fun e => e.elim) (fun _ => ())
  vlabel_fV := by
    rintro (i | i | k)
    · rfl
    · rfl
    · exact getElem_tail b o p hp k
  elabel_fE := by
    rintro (e | e)
    · exact e.elim
    · rfl
  src_fE := by
    rintro (e | e)
    · exact e.elim
    · exact (map_map₃ _ _ _ _ _ (by intro _; rfl)).symm
  tgt_fE := by
    rintro (e | e)
    · exact e.elim
    · exact (map_finRange_getElem p (length_tail b o p hp) Sum.inl).symm.trans
        (map_map₃ _ _ _ _ _ (by intro _; rfl)).symm

/-- The only vertices of the box next to identities that are not outputs are the sources of the
box. -/
theorem not_mem_outputs_tail {v : (tensor (id (T := T) b) (box o)).graph.V}
    (hv : v ∉ (tensor (id (T := T) b) (box o)).outputs) : ∃ k, v = .inr (.inl k) := by
  rcases v with i | i | k
  · exact (hv (List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i)))).elim
  · exact ⟨i, rfl⟩
  · exact (hv (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_map_of_mem (List.mem_finRange k))))).elim

/-- The tail is a box next to identities, followed by merges. -/
theorem compose_equiv_tail :
    compose (tensor (id (T := T) b) (box o)) (ofFn (tailFn b o p hp) (tailFn_typed b o p hp)) ≈
      tail b o p hp := by
  refine compose_equiv_of_cover (tailα b o p hp)
    { fV := .inl
      fE := fun e => e.elim
      vlabel_fV := fun _ => rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim } ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    rcases append_cases i with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · rw [legR_tensor_appendL, legL_ofFn, tailFn_appendL, legR_id]
      rfl
    · rw [legR_tensor_appendR, legL_ofFn, tailFn_appendR, legR_box]
      rfl
  · exact fun _ _ h => Sum.inl_injective h
  · intro v hv u h
    obtain ⟨k, rfl⟩ := not_mem_outputs_tail b o hv
    rcases u with i | i | k'
    · cases h
    · cases h
      rfl
    · cases h
  · intro v hv w h
    obtain ⟨k, rfl⟩ := not_mem_outputs_tail b o hv
    cases h
  · rintro (i | k)
    · exact .inr ⟨i, rfl⟩
    · exact .inl ⟨.inr (.inl k), rfl⟩
  · rintro (e | e) (e' | e') h
    · exact e.elim
    · exact e.elim
    · exact e'.elim
    · rfl
  · exact fun e => e.elim
  · exact fun _ e => e.elim
  · intro x
    exact .inl ⟨.inr (), rfl⟩
  · exact (List.map_append ..).trans (congrArg₂ (· ++ ·)
      (map_map₂ _ _ _ _ fun _ => rfl) (map_map₃ _ _ _ _ _ fun _ => rfl))
  · rfl

end tail

/-! ### Removing a last hyperedge -/

section eraseLast

variable (F : OpenHypergraph T a b) (e : F.graph.E)

/-- `F` without the hyperedge `e`, whose sources become outputs, after those of `F`. -/
def eraseLast : OpenHypergraph T a (b ++ T.dom (F.graph.elabel e)) where
  graph := F.graph.erase e
  inputs := F.inputs
  outputs := F.outputs ++ F.graph.src e
  inputs_typed := F.inputs_typed
  outputs_typed := by
    show (F.outputs ++ F.graph.src e).map F.graph.vlabel = _
    rw [List.map_append, F.outputs_typed, F.graph.src_typed]

theorem card_eraseLast : Nat.card (F.eraseLast e).graph.E < Nat.card F.graph.E :=
  Finite.card_subtype_lt (p := (· ≠ e)) (not_not.2 rfl)

variable {F}

theorem Acyclic.eraseLast (h : F.Acyclic) : (F.eraseLast e).Acyclic :=
  Hypergraph.Acyclic.of_hom (F.graph.eraseι e) h

/-- A source of a hyperedge of a right-monogamous open hypergraph is read by it alone, once. -/
theorem RightMonogamous.src_unique (hF : F.RightMonogamous) {e e' : F.graph.E}
    {i : Fin (F.graph.src e).length} {i' : Fin (F.graph.src e').length}
    (h : (F.graph.src e)[i] = (F.graph.src e')[i']) : e = e' ∧ (i : ℕ) = i' :=
  degree_eq_one_unique (hF.outDegree_of_not_mem _ (hF.not_mem_outputs e _ (List.getElem_mem _)))
    rfl h.symm

theorem RightMonogamous.nodup_src (hF : F.RightMonogamous) : (F.graph.src e).Nodup :=
  List.nodup_iff_injective_get.2 fun _ _ h => Fin.ext (hF.src_unique h).2

theorem RightMonogamous.eraseLast (hF : F.RightMonogamous) : (F.eraseLast e).RightMonogamous := by
  refine ⟨hF.nodup.append (hF.nodup_src e)
    (fun v hv hv' => hF.not_mem_outputs e v hv' hv), fun v hv => ?_, fun v hv => ?_⟩
  · refine outDegree_eq_zero_iff.2 fun e' hv' => ?_
    rcases List.mem_append.1 hv with hv | hv
    · exact hF.not_mem_outputs e'.1 v hv' hv
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
      obtain ⟨i', hi', h⟩ := List.mem_iff_getElem.1 hv'
      exact e'.2 (hF.src_unique (i := ⟨i', hi'⟩) (i' := ⟨i, hi⟩) h).1
  · have hv' : v ∉ F.outputs := fun h => hv (List.mem_append_left _ h)
    have hve : v ∉ F.graph.src e := fun h => hv (List.mem_append_right _ h)
    refine (outDegree_map (F.graph.eraseι e) (fun _ h => h) Subtype.val_injective
      (fun e' he' => ⟨⟨e', fun h => hve (h ▸ he')⟩, rfl⟩)).symm.trans ?_
    exact hF.outDegree_of_not_mem v hv'

variable (F)
variable (p : List (Fin b.length)) (hp : p.map (b[·]) = T.cod (F.graph.elabel e))
  (hpe : p.map F.legR.fV = F.graph.tgt e)

/-- The tail, sent to the removed hyperedge, its sources and the outputs of `F`. -/
def eraseLastβ : (tail b (F.graph.elabel e) p hp).graph ⟶ F.graph where
  fV := Sum.elim F.legR.fV (fun k => (F.graph.src e)[(k : ℕ)]'(by
    rw [length_src]
    exact k.isLt))
  fE _ := e
  vlabel_fV := by
    rintro (i | k)
    · exact F.legR.vlabel_fV i
    · have := List.getElem_of_eq (F.graph.src_typed e) (i := k) (by simp [length_src])
      rw [List.getElem_map] at this
      exact this
  elabel_fE _ := rfl
  src_fE _ := ((map_finRange_getElem _ (length_src _ e) _root_.id).trans
    (List.map_id _)).symm.trans (map_map₂ _ _ _ _ (by intro _; rfl)).symm
  tgt_fE _ := by
    rw [← hpe]
    exact (map_map₂ _ _ _ _ (by intro _; rfl)).symm

include hpe in
/-- Removing a last hyperedge, then putting it back as a tail. -/
theorem compose_eraseLast_tail (hF : F.RightMonogamous) :
    compose (F.eraseLast e) (tail b (F.graph.elabel e) p hp) ≈ F := by
  have hlen := F.length_outputs
  refine compose_equiv_of_cover (F.graph.eraseι e) (eraseLastβ F e p hp hpe)
    ?_ ?_ (fun _ _ _ h => h) ?_ (fun x => .inl ⟨x, rfl⟩) Subtype.val_injective
    (fun _ _ _ => rfl) (fun e' _ => e'.2) ?_ (List.map_id' _) ?_
  · intro i
    rcases append_cases i with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simp only [legR, legL, eraseLast, tail, eraseLastβ, eraseι, appendL]
      conv_lhs => rw [List.getElem_append_left (by rw [hlen]; exact j.isLt)]
      conv_rhs => rw [List.getElem_append_left (by simp)]
      simp
    · simp only [legR, legL, eraseLast, tail, eraseLastβ, eraseι, appendR]
      conv_lhs => rw [List.getElem_append_right (by omega)]
      conv_rhs => rw [List.getElem_append_right (by simp)]
      simp [hlen]
  · rintro (i | k) (i' | k') h <;> simp only [eraseLastβ, legR, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl (Fin.ext ((hF.nodup.getElem_inj_iff).1 h))
    · exact (hF.not_mem_outputs e _ (List.getElem_mem _)
        (by rw [← h]; exact List.getElem_mem _)).elim
    · exact (hF.not_mem_outputs e _ (List.getElem_mem _) (by rw [h]; exact List.getElem_mem _)).elim
    · exact congrArg Sum.inr (Fin.ext ((hF.nodup_src e).getElem_inj_iff.1 h))
  · rintro v hv (i | k) h <;> simp only [eraseLastβ, eraseι, legR, Sum.elim_inl, Sum.elim_inr] at h
    · exact hv (List.mem_append_left _ (by rw [h]; exact List.getElem_mem _))
    · exact hv (List.mem_append_right _ (by rw [h]; exact List.getElem_mem _))
  · intro x
    by_cases hx : x = e
    · exact .inr ⟨(), hx.symm⟩
    · exact .inl ⟨⟨x, hx⟩, rfl⟩
  · exact (map_map₂ _ _ _ _ (by intro _; rfl)).trans (map_finRange_legR F)

end eraseLast

/-! ### The induction principle -/

/-- The tail of a hyperedge is built from generators. -/
theorem Closed.tail {P : ∀ {a b : Mono S}, OpenHypergraph T a b → Prop} (hP : Closed P)
    (b : Mono S) (o : Op) (p : List (Fin b.length)) (hp : p.map (b[·]) = T.cod o) :
    P (tail b o p hp) :=
  hP.equiv (compose_equiv_tail b o p hp) (hP.compose
    (((rightIso_id b).rightMonogamous).tensor (monogamous_box o).2)
    ((acyclic_id b).tensor (acyclic_box o))
    (rightMonogamous_ofFn _ _) (acyclic_ofFn _ _)
    (hP.tensor ((rightIso_id b).rightMonogamous) (acyclic_id b) (monogamous_box o).2 (acyclic_box o)
      (hP.id b) (hP.box o))
    (hP.ofFn _ _ _ _))

theorem rightMonogamous_tail (b : Mono S) (o : Op) (p : List (Fin b.length))
    (hp : p.map (b[·]) = T.cod o) : (tail (T := T) b o p hp).RightMonogamous :=
  (rightMonogamous_iff_of_equiv (compose_equiv_tail b o p hp)).1
    ((((rightIso_id b).rightMonogamous).tensor (monogamous_box o).2).compose
      (rightMonogamous_ofFn _ _))

theorem acyclic_tail (b : Mono S) (o : Op) (p : List (Fin b.length))
    (hp : p.map (b[·]) = T.cod o) : (tail (T := T) b o p hp).Acyclic :=
  (acyclic_iff_of_equiv (compose_equiv_tail b o p hp)).1
    (Acyclic.compose_of_rightMonogamous
      (((rightIso_id b).rightMonogamous).tensor (monogamous_box o).2)
      ((acyclic_id b).tensor (acyclic_box o)) (acyclic_ofFn _ _))

/-- **Induction principle for right-monogamous acyclic open hypergraphs.** A property that is
invariant under isomorphism, holds for identities, symmetries of two wires, merging, its unit and
boxes, and is closed under composition and tensor product of right-monogamous acyclic open
hypergraphs, holds for every right-monogamous acyclic open hypergraph. -/
theorem rightMonogamous_acyclic_induction {P : ∀ {a b : Mono S}, OpenHypergraph T a b → Prop}
    (hP : Closed P) {a b : Mono S} (F : OpenHypergraph T a b) (hF : F.RightMonogamous)
    (hA : F.Acyclic) : P F := by
  induction hn : Nat.card F.graph.E using Nat.strong_induction_on generalizing a b F with
  | _ n ih =>
  subst hn
  rcases isEmpty_or_nonempty F.graph.E with hE | hE
  · exact hP.rightIso ⟨hE, hF.nodup, fun v => by
      by_contra hv
      have := hF.outDegree_of_not_mem v hv
      rw [outDegree_of_isEmpty] at this
      exact absurd this zero_ne_one⟩
  · obtain ⟨e, he⟩ := Hypergraph.Acyclic.exists_last hA
    have hout : ∀ v ∈ F.graph.tgt e, ∃ j, F.legR.fV j = v := fun v hv => by
      by_cases h : v ∈ F.outputs
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 h
        exact ⟨⟨i, F.length_outputs ▸ hi⟩, rfl⟩
      · have := hF.outDegree_of_not_mem v h
        rw [outDegree_eq_zero_iff.2 fun e' => he e' v hv] at this
        exact absurd this zero_ne_one
    choose pos hpos using hout
    let p := List.pmap (P := (· ∈ F.graph.tgt e)) pos (F.graph.tgt e) (fun _ h => h)
    have key : ∀ (l : List F.graph.V) (hl : ∀ v ∈ l, v ∈ F.graph.tgt e),
        (l.pmap pos hl).map F.legR.fV = l := by
      intro l hl
      induction l with
      | nil => rfl
      | cons v l ih => simp only [List.pmap, List.map_cons, hpos, ih]
    have hpe : p.map F.legR.fV = F.graph.tgt e := key _ _
    have hp : p.map (b[·]) = T.cod (F.graph.elabel e) := by
      rw [← F.graph.tgt_typed e, ← hpe, List.map_map]
      exact List.map_congr_left fun j _ => (F.legR.vlabel_fV j).symm
    exact hP.equiv (compose_eraseLast_tail F e p hp hpe hF)
      (hP.compose (hF.eraseLast e) (hA.eraseLast e) (rightMonogamous_tail _ _ _ _)
        (acyclic_tail _ _ _ _) (ih _ (card_eraseLast F e) _ (hF.eraseLast e) (hA.eraseLast e) rfl)
        (hP.tail _ _ _ _))

end OpenHypergraph

end Dataflow
