/-
Acyclic open hypergraphs: those whose hypergraph has no directed cycle.

Acyclicity is invariant under isomorphism, holds of the generators, and is preserved by the
tensor product. It is preserved by composition when the outputs of the first factor are distinct
and read by no hyperedge (Milosavljević, Piedeleu and Zanasi, *Rewriting for symmetric monoidal
categories with commutative (co)monoid structure*, Prop. 3.7): a path can then go from the first
factor into the second, but not back.
-/
import Dataflow.Hypergraph.Acyclic
import Dataflow.OpenHypergraph.Category
import Dataflow.OpenHypergraph.Gluing

namespace Dataflow

open CategoryTheory Hypergraph

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

namespace OpenHypergraph

variable {a b c a' b' : Mono S}

/-- The underlying hypergraph has no directed cycle. -/
def Acyclic (F : OpenHypergraph T a b) : Prop := F.graph.Acyclic

/-! ### Invariance -/

theorem Acyclic.of_iso {F G : OpenHypergraph T a b} (e : Iso F G) (h : F.Acyclic) : G.Acyclic :=
  Hypergraph.Acyclic.of_iso e.iso h

theorem acyclic_iff_of_equiv {F G : OpenHypergraph T a b} (h : F ≈ G) :
    F.Acyclic ↔ G.Acyclic :=
  let ⟨e⟩ := h
  ⟨.of_iso e, .of_iso e.symm⟩

theorem Acyclic.cast {F : OpenHypergraph T a b} (h : F.Acyclic) {a' b' : Mono S} (ha : a = a')
    (hb : b = b') : (F.cast ha hb).Acyclic := h

/-! ### Generators -/

theorem acyclic_ofDiscrete (V : Type) [Finite V] (vlabel : V → S) (inputs outputs : List V)
    (hin : inputs.map vlabel = a) (hout : outputs.map vlabel = b) :
    (ofDiscrete (T := T) V vlabel inputs outputs hin hout).Acyclic :=
  have : IsEmpty (ofDiscrete (T := T) V vlabel inputs outputs hin hout).graph.E :=
    ⟨fun e => Empty.elim e⟩
  acyclic_of_isEmpty

theorem acyclic_id (a : Mono S) : (id (T := T) a).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _
theorem acyclic_swap (a b : Mono S) : (swap (T := T) a b).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _
theorem acyclic_copy (s : S) : (copy (T := T) s).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _
theorem acyclic_discard (s : S) : (discard (T := T) s).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _
theorem acyclic_merge (s : S) : (merge (T := T) s).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _
theorem acyclic_unit (s : S) : (unit (T := T) s).Acyclic := acyclic_ofDiscrete _ _ _ _ _ _

/-- A box has no cycle: its hyperedge goes from its input vertices to its output vertices. -/
theorem acyclic_box (o : Op) : (box (T := T) o).Acyclic := by
  intro v h
  obtain ⟨_, ⟨_, hv, _⟩, _⟩ := Relation.TransGen.head'_iff.1 h
  obtain ⟨_, _, _, _, hv'⟩ := Relation.TransGen.tail'_iff.1 h
  obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
  obtain ⟨_, _, hj⟩ := List.mem_map.1 hv'
  cases hj

/-! ### The tensor product -/

theorem Acyclic.tensor {F : OpenHypergraph T a b} {G : OpenHypergraph T a' b'} (hF : F.Acyclic)
    (hG : G.Acyclic) : (tensor F G).Acyclic :=
  Hypergraph.Acyclic.union hF hG

/-! ### Composition -/

section compose

variable {F : OpenHypergraph T a b} {G : OpenHypergraph T b c} (hnd : F.outputs.Nodup)
  (hread : ∀ e, ∀ u ∈ F.graph.src e, u ∉ F.outputs)

include hnd hread

omit hnd in
/-- A step in the composite is a step in `F`, from a vertex that is not an output, or a step in
`G`. -/
theorem adj_compose {x y : (compose F G).graph.V} (h : (compose F G).graph.Adj x y) :
    (∃ u u', u ∉ F.outputs ∧ x = (pushoutInl F.legR G.legL).fV u ∧
        y = (pushoutInl F.legR G.legL).fV u' ∧ F.graph.Adj u u') ∨
      ∃ w w', x = (pushoutInr F.legR G.legL).fV w ∧ y = (pushoutInr F.legR G.legL).fV w' ∧
        G.graph.Adj w w' := by
  obtain ⟨x', hx, hy⟩ := h
  rcases edge_cases x' with ⟨e, rfl⟩ | ⟨e, rfl⟩
  · rw [Hom.src_fE] at hx
    rw [Hom.tgt_fE] at hy
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
    obtain ⟨u', hu', rfl⟩ := List.mem_map.1 hy
    exact .inl ⟨u, u', hread e u hu, rfl, rfl, e, hu, hu'⟩
  · rw [Hom.src_fE] at hx
    rw [Hom.tgt_fE] at hy
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hy
    exact .inr ⟨w, w', rfl, rfl, e, hw, hw'⟩

/-- A path from a vertex of `G` stays in `G`. -/
theorem transGen_compose_inr {w : G.graph.V} {y : (compose F G).graph.V}
    (h : Relation.TransGen (compose F G).graph.Adj ((pushoutInr F.legR G.legL).fV w) y) :
    ∃ w', y = (pushoutInr F.legR G.legL).fV w' ∧ Relation.TransGen G.graph.Adj w w' := by
  have injV := pushoutInr_injective (G := G) hnd
  induction h with
  | single h =>
    rcases adj_compose hread h with ⟨u, _, hu, hx, -, -⟩ | ⟨w₁, w', hx, rfl, hw⟩
    · exact absurd hx.symm (pushoutInl_ne_pushoutInr hnd hu w)
    · obtain rfl := injV hx
      exact ⟨w', rfl, .single hw⟩
  | tail _ h ih =>
    obtain ⟨w₀, rfl, hw₀⟩ := ih
    rcases adj_compose hread h with ⟨u, _, hu, hx, -, -⟩ | ⟨w₁, w', hx, rfl, hw⟩
    · exact absurd hx.symm (pushoutInl_ne_pushoutInr hnd hu w₀)
    · obtain rfl := injV hx
      exact ⟨w', rfl, hw₀.tail hw⟩

/-- A path from a vertex of `F` that is not an output stays in `F`, or ends in `G`. -/
theorem transGen_compose_inl {u : F.graph.V} (hu : u ∉ F.outputs) {y : (compose F G).graph.V}
    (h : Relation.TransGen (compose F G).graph.Adj ((pushoutInl F.legR G.legL).fV u) y) :
    (∃ u', y = (pushoutInl F.legR G.legL).fV u' ∧ Relation.TransGen F.graph.Adj u u') ∨
      ∃ w, y = (pushoutInr F.legR G.legL).fV w := by
  induction h with
  | single h =>
    rcases adj_compose hread h with ⟨u₁, u', hu₁, hx, rfl, hadj⟩ | ⟨w, w', hx, rfl, -⟩
    · obtain rfl := pushoutInl_eq hnd hu₁ hx
      exact .inl ⟨u', rfl, .single hadj⟩
    · exact absurd hx (pushoutInl_ne_pushoutInr hnd hu w)
  | tail _ h ih =>
    rcases adj_compose hread h with ⟨u₁, u', hu₁, hx, rfl, hadj⟩ | ⟨w, w', -, rfl, -⟩
    · rcases ih with ⟨u₀, rfl, h₀⟩ | ⟨w, rfl⟩
      · obtain rfl := pushoutInl_eq hnd hu₁ hx
        exact .inl ⟨u', rfl, h₀.tail hadj⟩
      · exact absurd hx.symm (pushoutInl_ne_pushoutInr hnd hu₁ w)
    · exact .inr ⟨w', rfl⟩

/-- A composite of acyclic open hypergraphs is acyclic when the outputs of the first are distinct
and read by none of its hyperedges. -/
theorem Acyclic.compose (aF : F.Acyclic) (aG : G.Acyclic) : (compose F G).Acyclic := by
  intro x hx
  rcases vertex_cases x with ⟨v, hv, rfl⟩ | ⟨w, rfl⟩
  · rcases transGen_compose_inl hnd hread hv hx with ⟨u', h, h'⟩ | ⟨w, h⟩
    · obtain rfl := pushoutInl_eq hnd hv h.symm
      exact aF _ h'
    · exact pushoutInl_ne_pushoutInr hnd hv w h
  · obtain ⟨w', h, h'⟩ := transGen_compose_inr hnd hread hx
    obtain rfl := pushoutInr_injective hnd h
    exact aG _ h'

end compose

end OpenHypergraph

/-! ### On morphisms of the category of open hypergraphs -/

namespace Boundary

variable {X Y : Boundary T} {a b : Mono S}

/-- The morphism is the class of an acyclic open hypergraph. -/
def IsAcyclic (f : X ⟶ Y) : Prop :=
  Quotient.lift (fun F : OpenHypergraph T X.mono Y.mono => F.Acyclic)
    (fun _ _ h => propext (OpenHypergraph.acyclic_iff_of_equiv h)) f

@[simp] theorem isAcyclic_homOf (F : OpenHypergraph T a b) :
    IsAcyclic (homOf F) ↔ F.Acyclic := Iff.rfl

end Boundary

end Dataflow
