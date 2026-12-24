/-
The shape of a composite of open hypergraphs whose first factor has distinct outputs.

The composite of `F` and `G` glues the `i`-th output of `F` to the `i`-th input of `G`. When the
outputs of `F` are distinct, each of them is glued to a single vertex of `G`, so no two vertices of
`G` are identified. The vertices of the composite are then those of `G` and those of `F` that are
not outputs, and its hyperedges are those of `F` and those of `G`.
-/
import Dataflow.OpenHypergraph.Basic

namespace Dataflow

open CategoryTheory Hypergraph

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

noncomputable section

namespace OpenHypergraph

open Classical

variable {a b c : Mono S} (F : OpenHypergraph T a b) (G : OpenHypergraph T b c)

/-- The vertex of `G` that a vertex of `F` is glued to, if it is an output of `F`. -/
def glue (v : F.graph.V) : F.graph.V ⊕ G.graph.V :=
  if h : v ∈ F.outputs then
    .inr (G.legL.fV ⟨F.outputs.idxOf v, F.length_outputs ▸ List.idxOf_lt_length_of_mem h⟩)
  else .inl v

theorem glue_of_not_mem {v : F.graph.V} (h : v ∉ F.outputs) : glue F G v = .inl v := by
  simp [glue, h]

variable {F G}

theorem glue_legR (hnd : F.outputs.Nodup) (k : Fin b.length) :
    glue F G (F.legR.fV k) = .inr (G.legL.fV k) := by
  have hmem : F.legR.fV k ∈ F.outputs := List.getElem_mem _
  simp only [glue, hmem, ↓reduceDIte]
  congr
  exact hnd.idxOf_getElem _ _

/-- The normal form of a vertex of the composite: a vertex of `F` that is not an output, or a
vertex of `G`. -/
def normal (hnd : F.outputs.Nodup) : (compose F G).graph.V → F.graph.V ⊕ G.graph.V :=
  Quot.lift (Sum.elim (glue F G) Sum.inr) (by
    rintro _ _ ⟨k, rfl, rfl⟩
    exact glue_legR hnd k)

theorem normal_inl (hnd : F.outputs.Nodup) (v : F.graph.V) :
    normal hnd ((pushoutInl F.legR G.legL).fV v) = glue F G v := rfl

theorem normal_inr (hnd : F.outputs.Nodup) (w : G.graph.V) :
    normal hnd ((pushoutInr F.legR G.legL).fV w) = .inr w := rfl

/-- No two vertices of `G` are glued together. -/
theorem pushoutInr_injective (hnd : F.outputs.Nodup) :
    Function.Injective (pushoutInr F.legR G.legL).fV := fun w w' h => by
  have := congrArg (normal hnd) h
  rw [normal_inr, normal_inr] at this
  exact Sum.inr_injective this

/-- A vertex of `F` that is not an output is glued to no other vertex of `F`. -/
theorem pushoutInl_eq (hnd : F.outputs.Nodup) {u v : F.graph.V} (hv : v ∉ F.outputs)
    (h : (pushoutInl F.legR G.legL).fV u = (pushoutInl F.legR G.legL).fV v) : u = v := by
  have := congrArg (normal hnd) h
  rw [normal_inl, normal_inl, glue_of_not_mem _ _ hv] at this
  by_cases hu : u ∈ F.outputs
  · simp only [glue, hu, ↓reduceDIte] at this
    cases this
  · rw [glue_of_not_mem _ _ hu] at this
    exact Sum.inl_injective this

/-- A vertex of `F` that is not an output is glued to no vertex of `G`. -/
theorem pushoutInl_ne_pushoutInr (hnd : F.outputs.Nodup) {v : F.graph.V} (hv : v ∉ F.outputs)
    (w : G.graph.V) : (pushoutInl F.legR G.legL).fV v ≠ (pushoutInr F.legR G.legL).fV w := by
  intro h
  have := congrArg (normal hnd) h
  rw [normal_inl, normal_inr, glue_of_not_mem _ _ hv] at this
  cases this

/-- Every vertex of the composite is a vertex of `F` that is not an output, or a vertex of `G`. -/
theorem vertex_cases (x : (compose F G).graph.V) :
    (∃ v, v ∉ F.outputs ∧ x = (pushoutInl F.legR G.legL).fV v) ∨
      ∃ w, x = (pushoutInr F.legR G.legL).fV w := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with v | w
    · by_cases hv : v ∈ F.outputs
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hv
        exact .inr ⟨G.legL.fV ⟨i, F.length_outputs ▸ hi⟩,
          congrArg (fun m => m.fV ⟨i, F.length_outputs ▸ hi⟩) (pushout_condition F.legR G.legL)⟩
      · exact .inl ⟨v, hv, rfl⟩
    · exact .inr ⟨w, rfl⟩

/-- The hyperedges of the composite, as those of `F` and those of `G`: no hyperedges are glued,
since the interfaces have none. -/
def normalE : (compose F G).graph.E → F.graph.E ⊕ G.graph.E :=
  Quot.lift _root_.id (by rintro _ _ ⟨k, _⟩; exact k.elim)

theorem pushoutInl_fE_injective : Function.Injective (pushoutInl F.legR G.legL).fE :=
  fun _ _ h => Sum.inl_injective (congrArg normalE h)

theorem pushoutInr_fE_injective : Function.Injective (pushoutInr F.legR G.legL).fE :=
  fun _ _ h => Sum.inr_injective (congrArg normalE h)

/-- Every hyperedge of the composite is a hyperedge of `F` or a hyperedge of `G`. -/
theorem edge_cases (x : (compose F G).graph.E) :
    (∃ e, x = (pushoutInl F.legR G.legL).fE e) ∨ ∃ e, x = (pushoutInr F.legR G.legL).fE e := by
  induction x using Quot.ind with
  | mk x =>
    rcases x with e | e
    · exact .inl ⟨e, rfl⟩
    · exact .inr ⟨e, rfl⟩

/-! ### Recognising a composite -/

/-- A criterion for an open hypergraph `H` to be the composite of `F` and `G`. `F` and `G` map
into `H`, agreeing on the glued interface. Together they cover
`H`, and they overlap only there: `G` is embedded, a vertex of `F` that is not an output is hit
by nothing else, and no hyperedge is hit twice. -/
theorem compose_equiv_of_cover {H : OpenHypergraph T a c}
    (α : F.graph ⟶ H.graph) (β : G.graph ⟶ H.graph)
    (hw : ∀ i : Fin b.length, α.fV (F.legR.fV i) = β.fV (G.legL.fV i))
    (hβ : Function.Injective β.fV) (hα : ∀ v ∉ F.outputs, ∀ u, α.fV u = α.fV v → u = v)
    (hαβ : ∀ v ∉ F.outputs, ∀ w, α.fV v ≠ β.fV w)
    (hV : ∀ x, (∃ v, α.fV v = x) ∨ ∃ w, β.fV w = x)
    (hαE : Function.Injective α.fE) (hβE : Function.Injective β.fE)
    (hαβE : ∀ e e', α.fE e ≠ β.fE e') (hE : ∀ x, (∃ e, α.fE e = x) ∨ ∃ e, β.fE e = x)
    (hin : F.inputs.map α.fV = H.inputs) (hout : G.outputs.map β.fV = H.outputs) :
    compose F G ≈ H := by
  let m : (compose F G).graph ⟶ H.graph := pushoutDesc F.legR G.legL α β (by
    ext i
    · exact hw i
    · exact i.elim)
  have mV : ∀ v, m.fV ((pushoutInl F.legR G.legL).fV v) = α.fV v := fun _ => rfl
  have mW : ∀ w, m.fV ((pushoutInr F.legR G.legL).fV w) = β.fV w := fun _ => rfl
  have mE : ∀ e, m.fE ((pushoutInl F.legR G.legL).fE e) = α.fE e := fun _ => rfl
  have mE' : ∀ e, m.fE ((pushoutInr F.legR G.legL).fE e) = β.fE e := fun _ => rfl
  have hVb : Function.Bijective m.fV := by
    constructor
    · intro x y h
      rcases vertex_cases x with ⟨v, hv, rfl⟩ | ⟨w, rfl⟩ <;>
        rcases vertex_cases y with ⟨u, hu, rfl⟩ | ⟨w', rfl⟩
      · rw [mV, mV] at h
        rw [hα v hv u h.symm]
      · rw [mV, mW] at h
        exact absurd h (hαβ v hv w')
      · rw [mW, mV] at h
        exact absurd h.symm (hαβ u hu w)
      · rw [mW, mW] at h
        rw [hβ h]
    · intro x
      rcases hV x with ⟨v, rfl⟩ | ⟨w, rfl⟩
      · exact ⟨_, mV v⟩
      · exact ⟨_, mW w⟩
  have hEb : Function.Bijective m.fE := by
    constructor
    · intro x y h
      rcases edge_cases x with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;>
        rcases edge_cases y with ⟨e', rfl⟩ | ⟨e', rfl⟩
      · rw [mE, mE] at h
        rw [hαE h]
      · rw [mE, mE'] at h
        exact absurd h (hαβE e e')
      · rw [mE', mE] at h
        exact absurd h.symm (hαβE e' e)
      · rw [mE', mE'] at h
        rw [hβE h]
    · intro x
      rcases hE x with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨_, mE e⟩
      · exact ⟨_, mE' e⟩
  have := isIso_of_bijective m hVb hEb
  refine ⟨⟨asIso m, ?_, ?_⟩⟩
  · show (F.inputs.map (pushoutInl F.legR G.legL).fV).map m.fV = H.inputs
    rw [List.map_map]
    exact hin
  · show (G.outputs.map (pushoutInr F.legR G.legL).fV).map m.fV = H.outputs
    rw [List.map_map]
    exact hout

end OpenHypergraph

end

end Dataflow
