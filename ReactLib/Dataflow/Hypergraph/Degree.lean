/-
Degrees of vertices of hypergraphs.

Following Bonchi, Gadducci, Kissinger, Sobociński and Zanasi (*String diagram rewrite theory I*)
and Milosavljević, Piedeleu and Zanasi (*Rewriting for symmetric monoidal categories with
commutative (co)monoid structure*, Def. 3.2): the in-degree of a vertex is the number of times it
occurs among the targets of hyperedges, and its out-degree the number of times it occurs among
their sources, both counted with multiplicity.
-/
import Mathlib.Basic.Finite.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Dataflow.Hypergraph.Colimits

namespace Dataflow

open CategoryTheory

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

namespace Hypergraph

/-! ### Occurrences in a family of lists -/

section incidence

variable {V E V' E' : Type}

/-- The occurrences of `v` in the lists `l e`: an index `e` with a position of `v` in `l e`. -/
abbrev Incidence (l : E → List V) (v : V) : Type :=
  Σ e : E, {i : Fin (l e).length // (l e)[i] = v}

/-- The number of occurrences of `v` in the lists `l e`, counted with multiplicity. -/
noncomputable def degree (l : E → List V) (v : V) : ℕ := Nat.card (Incidence l v)

theorem degree_eq_zero_iff [Finite E] {l : E → List V} {v : V} :
    degree l v = 0 ↔ ∀ e, v ∉ l e := by
  rw [degree, Nat.card_eq_zero, or_iff_left (not_infinite_iff_finite.2 inferInstance)]
  constructor
  · intro h e hv
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
    exact h.false ⟨e, ⟨i, hi⟩, rfl⟩
  · intro h
    exact ⟨fun ⟨e, i, hi⟩ => h e (hi ▸ List.getElem_mem _)⟩

theorem degree_of_isEmpty [Finite E] [IsEmpty E] (l : E → List V) (v : V) : degree l v = 0 :=
  degree_eq_zero_iff.2 (fun e => isEmptyElim e)

/-- `v` occurs exactly once when some occurrence is the only one. -/
theorem degree_eq_one [Finite E] {l : E → List V} {v : V} (e : E) (i : Fin (l e).length)
    (h : (l e)[i] = v)
    (huniq : ∀ e' (i' : Fin (l e').length), (l e')[i'] = v → e' = e ∧ (i' : ℕ) = i) :
    degree l v = 1 := by
  refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun ⟨e₁, i₁, h₁⟩ ⟨e₂, i₂, h₂⟩ => ?_⟩, ⟨⟨e, i, h⟩⟩⟩
  obtain ⟨rfl, hi₁⟩ := huniq e₁ i₁ h₁
  obtain ⟨rfl, hi₂⟩ := huniq e₂ i₂ h₂
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext (hi₁.trans hi₂.symm))))

/-- `v` occurs exactly once when it occurs in a single list, which has no duplicates. -/
theorem degree_eq_one_of_nodup [Finite E] {l : E → List V} {v : V} (e : E) (hv : v ∈ l e)
    (hnd : (l e).Nodup) (hother : ∀ e', v ∈ l e' → e' = e) : degree l v = 1 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
  refine degree_eq_one e ⟨i, hi⟩ rfl (fun e' i' h' => ?_)
  obtain rfl := hother e' (h' ▸ List.getElem_mem _)
  exact ⟨rfl, hnd.getElem_inj_iff.1 h'⟩

/-- Degrees are preserved along maps of vertices and indices that map the lists to the lists, as
long as no other vertex is sent where `v` is, the map of indices is injective, and every list in
which the image of `v` occurs is in the image. -/
theorem degree_map [Finite E] [Finite E'] {l : E → List V} {l' : E' → List V'} (fV : V → V')
    (fE : E → E') {v : V} (hV : ∀ u, fV u = fV v → u = v) (hE : Function.Injective fE)
    (hl : ∀ e, l' (fE e) = (l e).map fV) (hcov : ∀ e', fV v ∈ l' e' → ∃ e, fE e = e') :
    degree l' (fV v) = degree l v := by
  have key : ∀ e (k : ℕ) (h₁ : k < (l' (fE e)).length) (h₂ : k < (l e).length),
      (l' (fE e))[k] = fV (l e)[k] := by
    intro e k h₁ h₂
    rw [List.getElem_of_eq (hl e) h₁, List.getElem_map]
  have hlen : ∀ e, (l e).length = (l' (fE e)).length := fun e => by simp [hl]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun p => ⟨fE p.1, ⟨Fin.cast (hlen p.1) p.2.1,
      (key _ _ _ p.2.1.isLt).trans (congrArg fV p.2.2)⟩⟩) ⟨?_, ?_⟩)
  · rintro ⟨e₁, i₁, h₁⟩ ⟨e₂, i₂, h₂⟩ h
    obtain ⟨h₃, h₄⟩ := Sigma.mk.inj h
    obtain rfl := hE h₃
    have h₅ := congrArg (fun x => x.1.val) (eq_of_heq h₄)
    simp only [Fin.val_cast] at h₅
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext h₅)))
  · rintro ⟨e', i', h'⟩
    obtain ⟨e, rfl⟩ := hcov e' (h' ▸ List.getElem_mem _)
    have hv : (l e)[Fin.cast (hlen e).symm i'] = v :=
      hV _ ((key e _ i'.isLt (by simp [hlen])).symm.trans h')
    exact ⟨⟨e, _, hv⟩, Sigma.ext rfl (heq_of_eq (Subtype.ext (Fin.ext rfl)))⟩

end incidence

/-! ### Degrees of vertices -/

section degrees

variable {G H : Hypergraph T}

/-- The in-degree of `v`: the number of times it occurs as a target of a hyperedge. -/
noncomputable def inDegree (G : Hypergraph T) (v : G.V) : ℕ := degree G.tgt v

/-- The out-degree of `v`: the number of times it occurs as a source of a hyperedge. -/
noncomputable def outDegree (G : Hypergraph T) (v : G.V) : ℕ := degree G.src v

theorem inDegree_eq_zero_iff {v : G.V} : G.inDegree v = 0 ↔ ∀ e, v ∉ G.tgt e :=
  degree_eq_zero_iff

theorem outDegree_eq_zero_iff {v : G.V} : G.outDegree v = 0 ↔ ∀ e, v ∉ G.src e :=
  degree_eq_zero_iff

theorem inDegree_of_isEmpty [IsEmpty G.E] (v : G.V) : G.inDegree v = 0 := degree_of_isEmpty _ _

theorem outDegree_of_isEmpty [IsEmpty G.E] (v : G.V) : G.outDegree v = 0 :=
  degree_of_isEmpty _ _

/-- Degrees are preserved along a morphism that sends no other vertex where `v` goes, is
injective on hyperedges, and whose image contains every hyperedge incident to the image of `v`.
-/
theorem inDegree_map (f : G ⟶ H) {v : G.V} (hV : ∀ u, f.fV u = f.fV v → u = v)
    (hE : Function.Injective f.fE) (hcov : ∀ e', f.fV v ∈ H.tgt e' → ∃ e, f.fE e = e') :
    H.inDegree (f.fV v) = G.inDegree v :=
  degree_map f.fV f.fE hV hE f.tgt_fE hcov

theorem outDegree_map (f : G ⟶ H) {v : G.V} (hV : ∀ u, f.fV u = f.fV v → u = v)
    (hE : Function.Injective f.fE) (hcov : ∀ e', f.fV v ∈ H.src e' → ∃ e, f.fE e = e') :
    H.outDegree (f.fV v) = G.outDegree v :=
  degree_map f.fV f.fE hV hE f.src_fE hcov

theorem fV_injective (e : G ≅ H) : Function.Injective e.hom.fV := fun x y h => by
  simpa using congrArg e.inv.fV h

theorem fE_injective (e : G ≅ H) : Function.Injective e.hom.fE := fun x y h => by
  have := congrArg e.inv.fE h
  rwa [← comp_fE, ← comp_fE, e.hom_inv_id, id_fE, id_fE] at this

theorem fE_surjective (e : G ≅ H) : Function.Surjective e.hom.fE := fun x =>
  ⟨e.inv.fE x, by rw [← comp_fE, e.inv_hom_id, id_fE]⟩

theorem inDegree_iso (e : G ≅ H) (v : G.V) : H.inDegree (e.hom.fV v) = G.inDegree v :=
  inDegree_map e.hom (fun _ h => fV_injective e h) (fE_injective e) (fun x _ => fE_surjective e x)

theorem outDegree_iso (e : G ≅ H) (v : G.V) : H.outDegree (e.hom.fV v) = G.outDegree v :=
  outDegree_map e.hom (fun _ h => fV_injective e h) (fE_injective e) (fun x _ => fE_surjective e x)

theorem inDegree_union_inl (v : G.V) :
    (union G H).inDegree ((inl : G ⟶ union G H).fV v) = G.inDegree v :=
  inDegree_map inl (fun _ h => Sum.inl_injective h) Sum.inl_injective (by
    rintro (e | e) h
    · exact ⟨e, rfl⟩
    · obtain ⟨_, _, hu⟩ := List.mem_map.1 h
      cases hu)

theorem inDegree_union_inr (v : H.V) :
    (union G H).inDegree ((inr : H ⟶ union G H).fV v) = H.inDegree v :=
  inDegree_map inr (fun _ h => Sum.inr_injective h) Sum.inr_injective (by
    rintro (e | e) h
    · obtain ⟨_, _, hu⟩ := List.mem_map.1 h
      cases hu
    · exact ⟨e, rfl⟩)

theorem outDegree_union_inl (v : G.V) :
    (union G H).outDegree ((inl : G ⟶ union G H).fV v) = G.outDegree v :=
  outDegree_map inl (fun _ h => Sum.inl_injective h) Sum.inl_injective (by
    rintro (e | e) h
    · exact ⟨e, rfl⟩
    · obtain ⟨_, _, hu⟩ := List.mem_map.1 h
      cases hu)

theorem outDegree_union_inr (v : H.V) :
    (union G H).outDegree ((inr : H ⟶ union G H).fV v) = H.outDegree v :=
  outDegree_map inr (fun _ h => Sum.inr_injective h) Sum.inr_injective (by
    rintro (e | e) h
    · obtain ⟨_, _, hu⟩ := List.mem_map.1 h
      cases hu
    · exact ⟨e, rfl⟩)

end degrees

end Hypergraph

end Dataflow
