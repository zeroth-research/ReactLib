/-
The laws of the symmetry of open hypergraphs, up to isomorphism: the symmetry is its own
inverse, it is natural, and it satisfies the hexagon equations. The tensor product of identities
is an identity.

All these laws compare open hypergraphs without hyperedges, whose inputs list each vertex exactly
once: their left legs are isomorphisms. Such an open hypergraph is determined by where its
outputs sit among its inputs, so two of them are isomorphic as soon as some map of vertices
matches their interfaces (`isoOfLeftIso`), and composing with one only moves outputs around
(`composeLeftIso`).
-/
import Dataflow.OpenHypergraph.Laws

namespace Dataflow

open CategoryTheory Hypergraph

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

noncomputable section

namespace OpenHypergraph

variable {a b c a' b' : Mono S}

/-! ### Positions in an appended monomial -/

/-- The `i`-th position of `a`, as a position of `a ++ b`. -/
def appendL (a b : Mono S) (i : Fin a.length) : Fin (a ++ b).length :=
  ⟨i, by simp; omega⟩

/-- The `i`-th position of `b`, as a position of `a ++ b`. -/
def appendR (a b : Mono S) (i : Fin b.length) : Fin (a ++ b).length :=
  ⟨a.length + i, by simp⟩

/-- The positions of `a ++ b` are those of `a`, then those of `b`. -/
theorem finRange_append (a b : Mono S) :
    List.finRange (a ++ b).length =
      (List.finRange a.length).map (appendL a b) ++ (List.finRange b.length).map (appendR a b) := by
  refine List.ext_getElem (by simp) (fun i h₁ h₂ => ?_)
  by_cases hi : i < a.length
  · rw [List.getElem_append_left (by simpa using hi)]
    simp [appendL]
  · rw [List.getElem_append_right (by simpa using hi)]
    simp [appendR]
    omega

/-! ### Open hypergraphs whose left or right leg is an isomorphism -/

/-- The left leg of `F` is an isomorphism: `F` has no hyperedges, and its inputs list each vertex
exactly once. -/
structure LeftIso (F : OpenHypergraph T a b) : Prop where
  isEmpty : IsEmpty F.graph.E
  nodup : F.inputs.Nodup
  mem : ∀ v, v ∈ F.inputs

/-- The right leg of `F` is an isomorphism: `F` has no hyperedges, and its outputs list each
vertex exactly once. -/
structure RightIso (F : OpenHypergraph T a b) : Prop where
  isEmpty : IsEmpty F.graph.E
  nodup : F.outputs.Nodup
  mem : ∀ v, v ∈ F.outputs

theorem LeftIso.exists_legL {F : OpenHypergraph T a b} (h : F.LeftIso) (v : F.graph.V) :
    ∃ i, F.legL.fV i = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (h.mem v)
  exact ⟨⟨i, F.length_inputs ▸ hi⟩, rfl⟩

theorem RightIso.exists_legR {F : OpenHypergraph T a b} (h : F.RightIso) (v : F.graph.V) :
    ∃ i, F.legR.fV i = v := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 (h.mem v)
  exact ⟨⟨i, F.length_outputs ▸ hi⟩, rfl⟩

theorem LeftIso.isIso {F : OpenHypergraph T a b} (h : F.LeftIso) : IsIso F.legL :=
  have := h.isEmpty
  isIso_of_bijective _
    ⟨fun _ _ hij => Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).1 hij), h.exists_legL⟩
    ⟨fun e => e.elim, fun e => isEmptyElim e⟩

theorem RightIso.isIso {F : OpenHypergraph T a b} (h : F.RightIso) : IsIso F.legR :=
  have := h.isEmpty
  isIso_of_bijective _
    ⟨fun _ _ hij => Fin.ext ((List.Nodup.getElem_inj_iff h.nodup).1 hij), h.exists_legR⟩
    ⟨fun e => e.elim, fun e => isEmptyElim e⟩

/-- `φ` maps the `i`-th input of `F` to the `i`-th input of `G`. -/
theorem map_legL_of_map_inputs {F : OpenHypergraph T a b} {G : OpenHypergraph T a c}
    {φ : F.graph.V → G.graph.V} (h : F.inputs.map φ = G.inputs) (i : Fin a.length) :
    φ (F.legL.fV i) = G.legL.fV i := by
  have := List.getElem_of_eq h (i := i.val) (by simp [F.length_inputs])
  rw [List.getElem_map] at this
  exact this

/-- `φ` maps the `i`-th input of `G` to the `i`-th output of `F`. -/
theorem map_legL_of_map_inputs_outputs {F : OpenHypergraph T a b} {G : OpenHypergraph T b c}
    {φ : G.graph.V → F.graph.V} (h : G.inputs.map φ = F.outputs) (i : Fin b.length) :
    φ (G.legL.fV i) = F.legR.fV i := by
  have := List.getElem_of_eq h (i := i.val) (by simp [G.length_inputs])
  rw [List.getElem_map] at this
  exact this

/-- `φ` maps the `i`-th output of `F` to the `i`-th input of `G`. -/
theorem map_legR_of_map_outputs_inputs {F : OpenHypergraph T a b} {G : OpenHypergraph T b c}
    {φ : F.graph.V → G.graph.V} (h : F.outputs.map φ = G.inputs) (i : Fin b.length) :
    φ (F.legR.fV i) = G.legL.fV i := by
  have := List.getElem_of_eq h (i := i.val) (by simp [F.length_outputs])
  rw [List.getElem_map] at this
  exact this

/-- Two open hypergraphs whose left legs are isomorphisms are isomorphic as soon as some map of
vertices sends the inputs and the outputs of the first to those of the second. -/
def isoOfLeftIso {F G : OpenHypergraph T a b} (hF : F.LeftIso) (hG : G.LeftIso)
    (φ : F.graph.V → G.graph.V) (hin : F.inputs.map φ = G.inputs)
    (hout : F.outputs.map φ = G.outputs) : Iso F G :=
  haveI := hF.isIso
  haveI := hG.isIso
  have key : (inv F.legL ≫ G.legL).fV = φ := by
    funext v
    obtain ⟨i, rfl⟩ := hF.exists_legL v
    rw [← comp_fV, IsIso.hom_inv_id_assoc, map_legL_of_map_inputs hin]
  { iso := (asIso F.legL).symm ≪≫ asIso G.legL
    inputs_eq := by
      show F.inputs.map (inv F.legL ≫ G.legL).fV = G.inputs
      rw [key, hin]
    outputs_eq := by
      show F.outputs.map (inv F.legL ≫ G.legL).fV = G.outputs
      rw [key, hout] }

/-- The composite of `F` with an open hypergraph `G` whose left leg is an isomorphism: the graph
and inputs of `F`, with the outputs of `G` sent into `F` by `g`, which matches the inputs of
`G` with the outputs of `F`. -/
def composeLeftIso (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) (hG : G.LeftIso)
    (g : G.graph.V → F.graph.V) (hg : G.inputs.map g = F.outputs) : OpenHypergraph T a c where
  graph := F.graph
  inputs := F.inputs
  outputs := G.outputs.map g
  inputs_typed := F.inputs_typed
  outputs_typed := by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left (fun v _ => ?_)) G.outputs_typed
    obtain ⟨i, rfl⟩ := hG.exists_legL v
    simp only [Function.comp_apply]
    rw [map_legL_of_map_inputs_outputs hg, Hom.vlabel_fV, Hom.vlabel_fV]

/-- Composing with an open hypergraph whose left leg is an isomorphism only moves the outputs. -/
def composeLeftIsoIso (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) (hG : G.LeftIso)
    (g : G.graph.V → F.graph.V) (hg : G.inputs.map g = F.outputs) :
    Iso (compose F G) (composeLeftIso F G hG g hg) :=
  haveI := hG.isIso
  { iso := (pushoutInlIso F.legR G.legL).symm
    inputs_eq := by
      show (F.inputs.map (pushoutInl F.legR G.legL).fV).map
        (pushoutInlIso F.legR G.legL).inv.fV = F.inputs
      rw [map_map_fV, inl_pushoutInlIso_inv]
      simp
    outputs_eq := by
      show (G.outputs.map (pushoutInr F.legR G.legL).fV).map
        (pushoutInlIso F.legR G.legL).inv.fV = G.outputs.map g
      rw [map_map_fV, inr_pushoutInlIso_inv]
      congr 1
      funext v
      obtain ⟨i, rfl⟩ := hG.exists_legL v
      rw [← comp_fV, IsIso.hom_inv_id_assoc, map_legL_of_map_inputs_outputs hg] }

/-- The composite of an open hypergraph `F` whose right leg is an isomorphism with `G`: the graph
and outputs of `G`, with the inputs of `F` sent into `G` by `h`, which matches the outputs of
`F` with the inputs of `G`. -/
def composeRightIso (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) (hF : F.RightIso)
    (h : F.graph.V → G.graph.V) (hh : F.outputs.map h = G.inputs) : OpenHypergraph T a c where
  graph := G.graph
  inputs := F.inputs.map h
  outputs := G.outputs
  inputs_typed := by
    rw [List.map_map]
    refine Eq.trans (List.map_congr_left (fun v _ => ?_)) F.inputs_typed
    obtain ⟨i, rfl⟩ := hF.exists_legR v
    simp only [Function.comp_apply]
    rw [map_legR_of_map_outputs_inputs hh, Hom.vlabel_fV, Hom.vlabel_fV]
  outputs_typed := G.outputs_typed

/-- Composing with an open hypergraph whose right leg is an isomorphism only moves the inputs. -/
def composeRightIsoIso (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) (hF : F.RightIso)
    (h : F.graph.V → G.graph.V) (hh : F.outputs.map h = G.inputs) :
    Iso (compose F G) (composeRightIso F G hF h hh) :=
  haveI := hF.isIso
  { iso := (pushoutInrIso F.legR G.legL).symm
    inputs_eq := by
      show (F.inputs.map (pushoutInl F.legR G.legL).fV).map
        (pushoutInrIso F.legR G.legL).inv.fV = F.inputs.map h
      rw [map_map_fV, inl_pushoutInrIso_inv]
      congr 1
      funext v
      obtain ⟨i, rfl⟩ := hF.exists_legR v
      rw [← comp_fV, IsIso.hom_inv_id_assoc, map_legR_of_map_outputs_inputs hh]
    outputs_eq := by
      show (G.outputs.map (pushoutInr F.legR G.legL).fV).map
        (pushoutInrIso F.legR G.legL).inv.fV = G.outputs
      rw [map_map_fV, inr_pushoutInrIso_inv]
      simp }

/-- A composite of open hypergraphs whose left legs are isomorphisms is isomorphic to a third
one as soon as maps of vertices match their interfaces. -/
theorem compose_equiv_of_leftIso {F : OpenHypergraph T a b} {G : OpenHypergraph T b c}
    {H : OpenHypergraph T a c} (hF : F.LeftIso) (hG : G.LeftIso) (hH : H.LeftIso)
    (g : G.graph.V → F.graph.V) (hg : G.inputs.map g = F.outputs)
    (φ : F.graph.V → H.graph.V) (hin : F.inputs.map φ = H.inputs)
    (hout : (G.outputs.map g).map φ = H.outputs) : compose F G ≈ H :=
  ((composeLeftIsoIso F G hG g hg).trans
    (isoOfLeftIso (F := composeLeftIso F G hG g hg) ⟨hF.isEmpty, hF.nodup, hF.mem⟩ hH φ hin
      hout)).equiv

/-! ### Closure properties -/

theorem LeftIso.cast {F : OpenHypergraph T a b} (h : F.LeftIso) {a' b' : Mono S} (ha : a = a')
    (hb : b = b') : (F.cast ha hb).LeftIso :=
  ⟨h.isEmpty, h.nodup, h.mem⟩

theorem leftIso_id (a : Mono S) : (id (T := T) a).LeftIso where
  isEmpty := ⟨fun e => Empty.elim e⟩
  nodup := List.nodup_finRange _
  mem := List.mem_finRange

theorem leftIso_swap (a b : Mono S) : (swap (T := T) a b).LeftIso where
  isEmpty := ⟨fun e => Empty.elim e⟩
  nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map Sum.inl_injective,
      (List.nodup_finRange _).map Sum.inr_injective, ?_⟩
    simp
  mem := by
    rintro (i | i)
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))

theorem rightIso_swap (a b : Mono S) : (swap (T := T) a b).RightIso where
  isEmpty := ⟨fun e => Empty.elim e⟩
  nodup := by
    rw [List.nodup_append]
    refine ⟨(List.nodup_finRange _).map Sum.inr_injective,
      (List.nodup_finRange _).map Sum.inl_injective, ?_⟩
    simp
  mem := by
    rintro (i | i)
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange i))
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))

theorem LeftIso.tensor {F : OpenHypergraph T a b} {G : OpenHypergraph T a' b'} (hF : F.LeftIso)
    (hG : G.LeftIso) : (tensor F G).LeftIso where
  isEmpty :=
    have := hF.isEmpty
    have := hG.isEmpty
    inferInstanceAs (IsEmpty (F.graph.E ⊕ G.graph.E))
  nodup := by
    rw [List.nodup_append]
    refine ⟨hF.nodup.map (fun _ _ h => Sum.inl_injective h),
      hG.nodup.map (fun _ _ h => Sum.inr_injective h), ?_⟩
    intro x hx y hy hxy
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
    exact Sum.inl_ne_inr hxy
  mem := by
    rintro (v | v)
    · exact List.mem_append_left _ (List.mem_map_of_mem (hF.mem v))
    · exact List.mem_append_right _ (List.mem_map_of_mem (hG.mem v))

/-! ### The tensor product of identities -/

/-- The tensor product of identities is an identity. -/
theorem tensor_id (a b : Mono S) : tensor (id (T := T) a) (id b) ≈ id (a ++ b) :=
  (isoOfLeftIso ((leftIso_id a).tensor (leftIso_id b)) (leftIso_id (a ++ b))
    (Sum.elim (appendL a b) (appendR a b)) h h).equiv
where
  h : ((List.finRange a.length).map (Sum.inl : _ → Fin a.length ⊕ Fin b.length) ++
      (List.finRange b.length).map Sum.inr).map (Sum.elim (appendL a b) (appendR a b)) =
      List.finRange (a ++ b).length := by
    simp [finRange_append, List.map_map, Function.comp_def]

/-! ### The symmetry is its own inverse -/

/-- The symmetry is its own inverse. -/
theorem swap_swap (a b : Mono S) : compose (swap (T := T) a b) (swap b a) ≈ id (a ++ b) :=
  compose_equiv_of_leftIso (leftIso_swap a b) (leftIso_swap b a) (leftIso_id (a ++ b))
    Sum.swap (by simp [swap, ofDiscrete, List.map_map, Function.comp_def])
    (Sum.elim (appendL a b) (appendR a b))
    (by simp [swap, id, ofDiscrete, finRange_append, List.map_map, Function.comp_def])
    (by simp [swap, id, ofDiscrete, finRange_append, List.map_map, Function.comp_def])

/-! ### Naturality of the symmetry -/

section naturality

variable (F : OpenHypergraph T a b) (G : OpenHypergraph T a' b')

/-- The sources of the symmetry, sent to the outputs of `F ⊗ G`. -/
def swapOutputs : (swap (T := T) b b').graph.V → (tensor F G).graph.V :=
  Sum.elim (fun i => .inl (F.legR.fV i)) (fun j => .inr (G.legR.fV j))

theorem map_swapOutputs :
    (swap (T := T) b b').inputs.map (swapOutputs F G) = (tensor F G).outputs := by
  simp only [swap, ofDiscrete, tensor, List.map_append, List.map_map, swapOutputs,
    ← map_finRange_legR F, ← map_finRange_legR G]
  rfl

/-- The targets of the symmetry, sent to the inputs of `G ⊗ F`. -/
def swapInputs : (swap (T := T) a a').graph.V → (tensor G F).graph.V :=
  Sum.elim (fun i => .inr (F.legL.fV i)) (fun j => .inl (G.legL.fV j))

theorem map_swapInputs :
    (swap (T := T) a a').outputs.map (swapInputs F G) = (tensor G F).inputs := by
  simp only [swap, ofDiscrete, tensor, List.map_append, List.map_map, swapInputs,
    ← map_finRange_legL F, ← map_finRange_legL G]
  rfl

/-- The symmetry is natural. -/
theorem swap_natural :
    compose (tensor F G) (swap b b') ≈ compose (swap a a') (tensor G F) := by
  refine Setoid.trans (composeLeftIsoIso _ _ (leftIso_swap b b') _ (map_swapOutputs F G)).equiv
    (Setoid.trans ?_
      (Setoid.symm (composeRightIsoIso _ _ (rightIso_swap a a') _ (map_swapInputs F G)).equiv))
  refine ⟨⟨unionComm F.graph G.graph, ?_, ?_⟩⟩
  · simp only [composeLeftIso, composeRightIso, tensor, swap, ofDiscrete, List.map_append,
      List.map_map, swapInputs, ← map_finRange_legL F, ← map_finRange_legL G]
    rfl
  · simp only [composeLeftIso, composeRightIso, tensor, swap, ofDiscrete, List.map_append,
      List.map_map, swapOutputs, ← map_finRange_legR F, ← map_finRange_legR G]
    rfl

end naturality

/-! ### The hexagon equations -/

section hexagon

variable (a b c : Mono S)

local notation "fin" x => List.finRange (List.length x)

/-- Crossing `a` over `b ++ c` is crossing it over `b`, then over `c`. -/
theorem hexagon_forward :
    compose ((tensor (swap a b) (id c)).cast rfl (List.append_assoc b a c))
        (tensor (id b) (swap a c)) ≈
      (swap (T := T) a (b ++ c)).cast (List.append_assoc a b c).symm (List.append_assoc b c a) := by
  -- The vertices of `(swap a b ⊗ id c)` are `(a ⊕ b) ⊕ c`, those of `id b ⊗ swap a c` are
  -- `b ⊕ (a ⊕ c)`, and those of `swap a (b ++ c)` are `a ⊕ (b ++ c)`.
  let g : Fin b.length ⊕ (Fin a.length ⊕ Fin c.length) →
      (Fin a.length ⊕ Fin b.length) ⊕ Fin c.length :=
    Sum.elim (fun j => .inl (.inr j)) (Sum.elim (fun i => .inl (.inl i)) .inr)
  let φ : (Fin a.length ⊕ Fin b.length) ⊕ Fin c.length → Fin a.length ⊕ Fin (b ++ c).length :=
    Sum.elim (Sum.elim .inl (fun j => .inr (appendL b c j))) (fun k => .inr (appendR b c k))
  have hg :
      ((fin b).map Sum.inl ++ ((fin a).map Sum.inl ++ (fin c).map Sum.inr).map Sum.inr).map g =
      ((fin b).map Sum.inr ++ (fin a).map Sum.inl).map Sum.inl ++ (fin c).map Sum.inr := by
    simp [g, List.map_map, Function.comp_def]
  have hin :
      (((fin a).map Sum.inl ++ (fin b).map Sum.inr).map Sum.inl ++ (fin c).map Sum.inr).map φ =
      (fin a).map Sum.inl ++ (List.finRange (b ++ c).length).map Sum.inr := by
    simp [φ, finRange_append, List.map_map, Function.comp_def]
  have hout : (((fin b).map Sum.inl ++ ((fin c).map Sum.inr ++ (fin a).map Sum.inl).map Sum.inr).map
      g).map φ = (List.finRange (b ++ c).length).map Sum.inr ++ (fin a).map Sum.inl := by
    simp [g, φ, finRange_append, List.map_map, Function.comp_def]
  exact compose_equiv_of_leftIso (((leftIso_swap a b).tensor (leftIso_id c)).cast _ _)
    ((leftIso_id b).tensor (leftIso_swap a c)) ((leftIso_swap a (b ++ c)).cast _ _) g hg φ hin hout

/-- Crossing `a ++ b` under `c` is crossing `b` under `c`, then `a`. -/
theorem hexagon_reverse :
    compose ((tensor (id a) (swap b c)).cast rfl (List.append_assoc a c b).symm)
        (tensor (swap a c) (id b)) ≈
      (swap (T := T) (a ++ b) c).cast (List.append_assoc a b c) (List.append_assoc c a b).symm := by
  -- The vertices of `id a ⊗ swap b c` are `a ⊕ (b ⊕ c)`, those of `swap a c ⊗ id b` are
  -- `(a ⊕ c) ⊕ b`, and those of `swap (a ++ b) c` are `(a ++ b) ⊕ c`.
  let g : (Fin a.length ⊕ Fin c.length) ⊕ Fin b.length →
      Fin a.length ⊕ (Fin b.length ⊕ Fin c.length) :=
    Sum.elim (Sum.elim .inl (fun k => .inr (.inr k))) (fun j => .inr (.inl j))
  let φ : Fin a.length ⊕ (Fin b.length ⊕ Fin c.length) → Fin (a ++ b).length ⊕ Fin c.length :=
    Sum.elim (fun i => .inl (appendL a b i)) (Sum.elim (fun j => .inl (appendR a b j)) .inr)
  have hg :
      (((fin a).map Sum.inl ++ (fin c).map Sum.inr).map Sum.inl ++ (fin b).map Sum.inr).map g =
      (fin a).map Sum.inl ++ ((fin c).map Sum.inr ++ (fin b).map Sum.inl).map Sum.inr := by
    simp [g, List.map_map, Function.comp_def]
  have hin :
      ((fin a).map Sum.inl ++ ((fin b).map Sum.inl ++ (fin c).map Sum.inr).map Sum.inr).map φ =
      (List.finRange (a ++ b).length).map Sum.inl ++ (fin c).map Sum.inr := by
    simp [φ, finRange_append, List.map_map, Function.comp_def]
  have hout : ((((fin c).map Sum.inr ++ (fin a).map Sum.inl).map Sum.inl ++ (fin b).map Sum.inr).map
      g).map φ = (fin c).map Sum.inr ++ (List.finRange (a ++ b).length).map Sum.inl := by
    simp [g, φ, finRange_append, List.map_map, Function.comp_def]
  exact compose_equiv_of_leftIso (((leftIso_id a).tensor (leftIso_swap b c)).cast _ _)
    ((leftIso_swap a c).tensor (leftIso_id b)) ((leftIso_swap (a ++ b) c).cast _ _) g hg φ hin hout

end hexagon

end OpenHypergraph

end

end Dataflow
