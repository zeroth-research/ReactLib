/-
Acyclicity of hypergraphs.

Following Milosavljević, Piedeleu and Zanasi (*Rewriting for symmetric monoidal categories with
commutative (co)monoid structure*, Def. 3.5): a hypergraph is acyclic when no vertex can reach
itself by going from the sources of a hyperedge to its targets.
-/
import Mathlib.Logic.Relation
import Dataflow.Hypergraph.Colimits

namespace Dataflow

open CategoryTheory

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

namespace Hypergraph

section acyclic

variable {G H : Hypergraph T}

/-- `v` is a source and `w` a target of the same hyperedge: `w` directly depends on `v`. -/
def Adj (G : Hypergraph T) (v w : G.V) : Prop := ∃ e, v ∈ G.src e ∧ w ∈ G.tgt e

/-- A hypergraph is acyclic when no vertex depends on itself: there is no directed cycle. -/
def Acyclic (G : Hypergraph T) : Prop := ∀ v, ¬ Relation.TransGen G.Adj v v

/-- Morphisms preserve adjacency. -/
theorem Adj.map (f : G ⟶ H) {v w : G.V} (h : G.Adj v w) : H.Adj (f.fV v) (f.fV w) :=
  let ⟨e, hv, hw⟩ := h
  ⟨f.fE e, by rw [f.src_fE]; exact List.mem_map_of_mem hv,
    by rw [f.tgt_fE]; exact List.mem_map_of_mem hw⟩

/-- A hypergraph with a morphism to an acyclic hypergraph is acyclic: its cycles would map to
cycles. -/
theorem Acyclic.of_hom (f : G ⟶ H) (h : H.Acyclic) : G.Acyclic := fun _ hv =>
  h _ (hv.lift f.fV (fun _ _ => Adj.map f))

theorem Acyclic.of_iso (e : G ≅ H) (h : G.Acyclic) : H.Acyclic := h.of_hom e.inv

theorem acyclic_of_isEmpty [IsEmpty G.E] : G.Acyclic := fun _ h => by
  obtain ⟨_, _, e, _⟩ := Relation.TransGen.tail'_iff.1 h
  exact isEmptyElim e

theorem adj_union_inl {v : G.V} {y : (union G H).V} (h : (union G H).Adj (.inl v) y) :
    ∃ w, y = .inl w ∧ G.Adj v w := by
  obtain ⟨e | e, hv, hy⟩ := h
  · obtain ⟨u, hu, hu'⟩ := List.mem_map.1 hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    cases hu'
    exact ⟨w, rfl, e, hu, hw⟩
  · obtain ⟨_, _, hu⟩ := List.mem_map.1 hv
    cases hu

theorem adj_union_inr {v : H.V} {y : (union G H).V} (h : (union G H).Adj (.inr v) y) :
    ∃ w, y = .inr w ∧ H.Adj v w := by
  obtain ⟨e | e, hv, hy⟩ := h
  · obtain ⟨_, _, hu⟩ := List.mem_map.1 hv
    cases hu
  · obtain ⟨u, hu, hu'⟩ := List.mem_map.1 hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hy
    cases hu'
    exact ⟨w, rfl, e, hu, hw⟩

theorem transGen_union_inl {v : G.V} {y : (union G H).V}
    (h : Relation.TransGen (union G H).Adj (.inl v) y) :
    ∃ w, y = .inl w ∧ Relation.TransGen G.Adj v w := by
  induction h with
  | single h =>
    obtain ⟨w, rfl, hw⟩ := adj_union_inl h
    exact ⟨w, rfl, .single hw⟩
  | tail _ h ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨u, rfl, hu⟩ := adj_union_inl h
    exact ⟨u, rfl, hw.tail hu⟩

theorem transGen_union_inr {v : H.V} {y : (union G H).V}
    (h : Relation.TransGen (union G H).Adj (.inr v) y) :
    ∃ w, y = .inr w ∧ Relation.TransGen H.Adj v w := by
  induction h with
  | single h =>
    obtain ⟨w, rfl, hw⟩ := adj_union_inr h
    exact ⟨w, rfl, .single hw⟩
  | tail _ h ih =>
    obtain ⟨w, rfl, hw⟩ := ih
    obtain ⟨u, rfl, hu⟩ := adj_union_inr h
    exact ⟨u, rfl, hw.tail hu⟩

/-- A disjoint union of acyclic hypergraphs is acyclic. -/
theorem Acyclic.union (hG : G.Acyclic) (hH : H.Acyclic) : (union G H).Acyclic := by
  rintro (v | v) h
  · obtain ⟨w, hw, h⟩ := transGen_union_inl h
    cases hw
    exact hG _ h
  · obtain ⟨w, hw, h⟩ := transGen_union_inr h
    cases hw
    exact hH _ h

end acyclic

end Hypergraph

end Dataflow
