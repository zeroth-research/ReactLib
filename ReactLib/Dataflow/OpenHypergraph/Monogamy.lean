/-
Left-, right- and fully monogamous open hypergraphs.

These conditions characterise the open hypergraphs that come from string diagrams of restricted
kinds:

* monogamous acyclic open hypergraphs are the plain string diagrams of a symmetric monoidal
  category (Bonchi, Gadducci, Kissinger, Sobociński and Zanasi, *String diagram rewrite theory
  I*);
* right-monogamous acyclic open hypergraphs are the string diagrams with a commutative monoid
  (merging and units) on every sort (Milosavljević, Piedeleu and Zanasi, *Rewriting for
  symmetric monoidal categories with commutative (co)monoid structure*);
* dually, left-monogamous acyclic open hypergraphs are the string diagrams with a commutative
  comonoid (copying and discarding) on every sort: dataflow, in which every value has exactly one
  producer but may be read any number of times.

Monogamy is stated with exact degrees: in left-monogamy, a vertex that is not an input has
in-degree exactly `1`, and dually for right-monogamy. Acyclicity is in
`Dataflow.OpenHypergraph.Acyclic`.
-/
import Mathlib.CategoryTheory.MorphismProperty.Composition
import Dataflow.Hypergraph.Degree
import Dataflow.OpenHypergraph.Acyclic
import Dataflow.OpenHypergraph.Symmetric

namespace Dataflow

open CategoryTheory Hypergraph

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

namespace OpenHypergraph

variable {a b a' b' : Mono S}

/-! ### The predicates -/

/-- Every vertex has exactly one producer: either it is an input, exactly once, and the target of
no hyperedge, or it is not an input and is the target of exactly one hyperedge. These are the
string diagrams with copying and discarding. -/
structure LeftMonogamous (F : OpenHypergraph T a b) : Prop where
  nodup : F.inputs.Nodup
  inDegree_of_mem : ∀ v ∈ F.inputs, F.graph.inDegree v = 0
  inDegree_of_not_mem : ∀ v ∉ F.inputs, F.graph.inDegree v = 1

/-- Every vertex has exactly one consumer: either it is an output, exactly once, and the source
of no hyperedge, or it is not an output and is the source of exactly one hyperedge. These are the
string diagrams with merging and units. -/
structure RightMonogamous (F : OpenHypergraph T a b) : Prop where
  nodup : F.outputs.Nodup
  outDegree_of_mem : ∀ v ∈ F.outputs, F.graph.outDegree v = 0
  outDegree_of_not_mem : ∀ v ∉ F.outputs, F.graph.outDegree v = 1

/-- Left- and right-monogamous: every vertex is a plain wire, with exactly one producer and one
consumer. -/
def Monogamous (F : OpenHypergraph T a b) : Prop := F.LeftMonogamous ∧ F.RightMonogamous

/-! ### Invariance under isomorphism -/

section iso

variable {F G : OpenHypergraph T a b}

theorem LeftMonogamous.of_iso (e : Iso F G) (h : F.LeftMonogamous) : G.LeftMonogamous := by
  have inj := fV_injective e.iso
  have hmem : ∀ v, e.iso.hom.fV v ∈ G.inputs ↔ v ∈ F.inputs := fun v => by
    rw [← e.inputs_eq, List.mem_map_of_injective inj]
  have hsurj : ∀ w, ∃ v, e.iso.hom.fV v = w := fun w => ⟨e.iso.inv.fV w, by simp⟩
  refine ⟨?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [← e.inputs_eq]
    exact h.nodup.map inj
  · obtain ⟨v, rfl⟩ := hsurj w
    rw [inDegree_iso]
    exact h.inDegree_of_mem v ((hmem v).1 hw)
  · obtain ⟨v, rfl⟩ := hsurj w
    rw [inDegree_iso]
    exact h.inDegree_of_not_mem v (mt (hmem v).2 hw)

theorem RightMonogamous.of_iso (e : Iso F G) (h : F.RightMonogamous) : G.RightMonogamous := by
  have inj := fV_injective e.iso
  have hmem : ∀ v, e.iso.hom.fV v ∈ G.outputs ↔ v ∈ F.outputs := fun v => by
    rw [← e.outputs_eq, List.mem_map_of_injective inj]
  have hsurj : ∀ w, ∃ v, e.iso.hom.fV v = w := fun w => ⟨e.iso.inv.fV w, by simp⟩
  refine ⟨?_, fun w hw => ?_, fun w hw => ?_⟩
  · rw [← e.outputs_eq]
    exact h.nodup.map inj
  · obtain ⟨v, rfl⟩ := hsurj w
    rw [outDegree_iso]
    exact h.outDegree_of_mem v ((hmem v).1 hw)
  · obtain ⟨v, rfl⟩ := hsurj w
    rw [outDegree_iso]
    exact h.outDegree_of_not_mem v (mt (hmem v).2 hw)

theorem Monogamous.of_iso (e : Iso F G) (h : F.Monogamous) : G.Monogamous :=
  ⟨h.1.of_iso e, h.2.of_iso e⟩

theorem leftMonogamous_iff_of_equiv (h : F ≈ G) : F.LeftMonogamous ↔ G.LeftMonogamous :=
  let ⟨e⟩ := h
  ⟨.of_iso e, .of_iso e.symm⟩

theorem rightMonogamous_iff_of_equiv (h : F ≈ G) : F.RightMonogamous ↔ G.RightMonogamous :=
  let ⟨e⟩ := h
  ⟨.of_iso e, .of_iso e.symm⟩

theorem monogamous_iff_of_equiv (h : F ≈ G) : F.Monogamous ↔ G.Monogamous :=
  let ⟨e⟩ := h
  ⟨.of_iso e, .of_iso e.symm⟩

end iso

/-! ### Changing the boundary -/

section cast

variable {F : OpenHypergraph T a b} {a' b' : Mono S} (ha : a = a') (hb : b = b')

theorem LeftMonogamous.cast (h : F.LeftMonogamous) : (F.cast ha hb).LeftMonogamous :=
  ⟨h.nodup, h.inDegree_of_mem, h.inDegree_of_not_mem⟩

theorem RightMonogamous.cast (h : F.RightMonogamous) : (F.cast ha hb).RightMonogamous :=
  ⟨h.nodup, h.outDegree_of_mem, h.outDegree_of_not_mem⟩

theorem Monogamous.cast (h : F.Monogamous) : (F.cast ha hb).Monogamous :=
  ⟨h.1.cast ha hb, h.2.cast ha hb⟩

end cast

/-! ### Generators -/

section generators

/-- An open hypergraph whose left leg is an isomorphism is left-monogamous: it has no
hyperedges, and its inputs list every vertex once. -/
theorem LeftIso.leftMonogamous {F : OpenHypergraph T a b} (h : F.LeftIso) : F.LeftMonogamous :=
  have := h.isEmpty
  ⟨h.nodup, fun v _ => inDegree_of_isEmpty v, fun v hv => absurd (h.mem v) hv⟩

/-- An open hypergraph whose right leg is an isomorphism is right-monogamous. -/
theorem RightIso.rightMonogamous {F : OpenHypergraph T a b} (h : F.RightIso) :
    F.RightMonogamous :=
  have := h.isEmpty
  ⟨h.nodup, fun v _ => outDegree_of_isEmpty v, fun v hv => absurd (h.mem v) hv⟩

theorem rightIso_id (a : Mono S) : (id (T := T) a).RightIso :=
  ⟨(leftIso_id a).isEmpty, (leftIso_id a).nodup, (leftIso_id a).mem⟩

theorem monogamous_id (a : Mono S) : (id (T := T) a).Monogamous :=
  ⟨(leftIso_id a).leftMonogamous, (rightIso_id a).rightMonogamous⟩

theorem monogamous_swap (a b : Mono S) : (swap (T := T) a b).Monogamous :=
  ⟨(leftIso_swap a b).leftMonogamous, (rightIso_swap a b).rightMonogamous⟩

theorem leftMonogamous_copy (s : S) : (copy (T := T) s).LeftMonogamous :=
  LeftIso.leftMonogamous
    ⟨⟨fun e => Empty.elim e⟩, List.nodup_singleton _, fun _ => List.mem_singleton_self _⟩

theorem leftMonogamous_discard (s : S) : (discard (T := T) s).LeftMonogamous :=
  LeftIso.leftMonogamous
    ⟨⟨fun e => Empty.elim e⟩, List.nodup_singleton _, fun _ => List.mem_singleton_self _⟩

theorem rightMonogamous_merge (s : S) : (merge (T := T) s).RightMonogamous :=
  RightIso.rightMonogamous
    ⟨⟨fun e => Empty.elim e⟩, List.nodup_singleton _, fun _ => List.mem_singleton_self _⟩

theorem rightMonogamous_unit (s : S) : (unit (T := T) s).RightMonogamous :=
  RightIso.rightMonogamous
    ⟨⟨fun e => Empty.elim e⟩, List.nodup_singleton _, fun _ => List.mem_singleton_self _⟩

/-- Copying reads its input twice. -/
theorem not_rightMonogamous_copy (s : S) : ¬ (copy (T := T) s).RightMonogamous := fun h => by
  have := h.nodup
  simp [copy] at this

/-- Discarding never reads its input. -/
theorem not_rightMonogamous_discard (s : S) : ¬ (discard (T := T) s).RightMonogamous := fun h => by
  have h₁ := h.outDegree_of_not_mem () List.not_mem_nil
  have : IsEmpty (discard (T := T) s).graph.E := ⟨fun e => Empty.elim e⟩
  exact absurd (h₁.symm.trans (outDegree_of_isEmpty (G := (discard (T := T) s).graph) ()))
    (by decide)

/-- Merging produces its output twice. -/
theorem not_leftMonogamous_merge (s : S) : ¬ (merge (T := T) s).LeftMonogamous := fun h => by
  have := h.nodup
  simp [merge] at this

/-- A unit produces its output from nothing. -/
theorem not_leftMonogamous_unit (s : S) : ¬ (unit (T := T) s).LeftMonogamous := fun h => by
  have h₁ := h.inDegree_of_not_mem () List.not_mem_nil
  have : IsEmpty (unit (T := T) s).graph.E := ⟨fun e => Empty.elim e⟩
  exact absurd (h₁.symm.trans (inDegree_of_isEmpty (G := (unit (T := T) s).graph) ()))
    (by decide)

/-- A box is a plain string diagram: each of its vertices is an interface on one side and an end
of its hyperedge on the other. -/
theorem monogamous_box (o : Op) : (box (T := T) o).Monogamous := by
  refine ⟨⟨(List.nodup_finRange _).map Sum.inl_injective, fun v hv => ?_, fun v hv => ?_⟩,
    ⟨(List.nodup_finRange _).map Sum.inr_injective, fun v hv => ?_, fun v hv => ?_⟩⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.1 hv
    refine inDegree_eq_zero_iff.2 (fun _ h => ?_)
    obtain ⟨_, _, hu⟩ := List.mem_map.1 h
    cases hu
  · rcases v with i | j
    · exact absurd (List.mem_map_of_mem (List.mem_finRange i)) hv
    · exact degree_eq_one_of_nodup () (List.mem_map_of_mem (List.mem_finRange j))
        ((List.nodup_finRange _).map Sum.inr_injective) (fun _ _ => rfl)
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hv
    refine outDegree_eq_zero_iff.2 (fun _ h => ?_)
    obtain ⟨_, _, hu⟩ := List.mem_map.1 h
    cases hu
  · rcases v with i | j
    · exact degree_eq_one_of_nodup () (List.mem_map_of_mem (List.mem_finRange i))
        ((List.nodup_finRange _).map Sum.inl_injective) (fun _ _ => rfl)
    · exact absurd (List.mem_map_of_mem (List.mem_finRange j)) hv

end generators

/-! ### The tensor product -/

section tensor

variable {G H : Hypergraph T}

theorem mem_union_inl {l : List G.V} {l' : List H.V} {v : G.V} :
    (inl : G ⟶ union G H).fV v ∈ l.map (inl : G ⟶ union G H).fV ++ l'.map (inr : H ⟶ _).fV ↔
      v ∈ l := by
  refine ⟨fun h => ?_, fun h => List.mem_append_left _ (List.mem_map_of_mem h)⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨u, hu, huv⟩ := List.mem_map.1 h
    cases huv
    exact hu
  · obtain ⟨_, _, huv⟩ := List.mem_map.1 h
    cases huv

theorem mem_union_inr {l : List G.V} {l' : List H.V} {v : H.V} :
    (inr : H ⟶ union G H).fV v ∈ l.map (inl : G ⟶ union G H).fV ++ l'.map (inr : H ⟶ _).fV ↔
      v ∈ l' := by
  refine ⟨fun h => ?_, fun h => List.mem_append_right _ (List.mem_map_of_mem h)⟩
  rcases List.mem_append.1 h with h | h
  · obtain ⟨_, _, huv⟩ := List.mem_map.1 h
    cases huv
  · obtain ⟨u, hu, huv⟩ := List.mem_map.1 h
    cases huv
    exact hu

theorem nodup_union {l : List G.V} {l' : List H.V} (h : l.Nodup) (h' : l'.Nodup) :
    (l.map (inl : G ⟶ union G H).fV ++ l'.map (inr : H ⟶ _).fV).Nodup := by
  rw [List.nodup_append]
  refine ⟨h.map (fun _ _ h => Sum.inl_injective h), h'.map (fun _ _ h => Sum.inr_injective h), ?_⟩
  intro x hx y hy hxy
  obtain ⟨u, -, rfl⟩ := List.mem_map.1 hx
  obtain ⟨w, -, rfl⟩ := List.mem_map.1 hy
  exact Sum.inl_ne_inr hxy

variable {F : OpenHypergraph T a b} {G : OpenHypergraph T a' b'}

theorem LeftMonogamous.tensor (hF : F.LeftMonogamous) (hG : G.LeftMonogamous) :
    (tensor F G).LeftMonogamous where
  nodup := nodup_union hF.nodup hG.nodup
  inDegree_of_mem := by
    rintro (v | v) hv
    · exact (inDegree_union_inl v).trans (hF.inDegree_of_mem v (mem_union_inl.1 hv))
    · exact (inDegree_union_inr v).trans (hG.inDegree_of_mem v (mem_union_inr.1 hv))
  inDegree_of_not_mem := by
    rintro (v | v) hv
    · exact (inDegree_union_inl v).trans (hF.inDegree_of_not_mem v (mt mem_union_inl.2 hv))
    · exact (inDegree_union_inr v).trans (hG.inDegree_of_not_mem v (mt mem_union_inr.2 hv))

theorem RightMonogamous.tensor (hF : F.RightMonogamous) (hG : G.RightMonogamous) :
    (tensor F G).RightMonogamous where
  nodup := nodup_union hF.nodup hG.nodup
  outDegree_of_mem := by
    rintro (v | v) hv
    · exact (outDegree_union_inl v).trans (hF.outDegree_of_mem v (mem_union_inl.1 hv))
    · exact (outDegree_union_inr v).trans (hG.outDegree_of_mem v (mem_union_inr.1 hv))
  outDegree_of_not_mem := by
    rintro (v | v) hv
    · exact (outDegree_union_inl v).trans (hF.outDegree_of_not_mem v (mt mem_union_inl.2 hv))
    · exact (outDegree_union_inr v).trans (hG.outDegree_of_not_mem v (mt mem_union_inr.2 hv))

theorem Monogamous.tensor (hF : F.Monogamous) (hG : G.Monogamous) : (tensor F G).Monogamous :=
  ⟨hF.1.tensor hG.1, hF.2.tensor hG.2⟩

end tensor

/-! ### Composition -/

section compose

variable {c : Mono S} {F : OpenHypergraph T a b} {G : OpenHypergraph T b c}

/-- The outputs of a right-monogamous open hypergraph are read by no hyperedge. -/
theorem RightMonogamous.not_mem_outputs (hF : F.RightMonogamous) (e : F.graph.E) :
    ∀ u ∈ F.graph.src e, u ∉ F.outputs := fun u hu h =>
  outDegree_eq_zero_iff.1 (hF.outDegree_of_mem u h) e hu

/-- The composite of right-monogamous open hypergraphs is right-monogamous (Milosavljević,
Piedeleu and Zanasi, Prop. 3.7). Its vertices are those of `G`, with their degrees in `G`, and
those of `F` that are not outputs, with their degrees in `F`. -/
theorem RightMonogamous.compose (hF : F.RightMonogamous) (hG : G.RightMonogamous) :
    (OpenHypergraph.compose F G).RightMonogamous := by
  have injV := pushoutInr_injective (G := G) hF.nodup
  have hmem : ∀ w, (pushoutInr F.legR G.legL).fV w ∈ (OpenHypergraph.compose F G).outputs ↔
      w ∈ G.outputs := fun w => List.mem_map_of_injective injV
  -- A vertex of `G` is read by hyperedges of `G` only: outputs of `F` are read by none.
  have hdegG : ∀ w, (OpenHypergraph.compose F G).graph.outDegree ((pushoutInr F.legR G.legL).fV w) =
      G.graph.outDegree w := fun w =>
    outDegree_map _ (fun _ h => injV h) pushoutInr_fE_injective (by
      intro x h
      rcases edge_cases x with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · rw [Hom.src_fE] at h
        obtain ⟨u, hu, huw⟩ := List.mem_map.1 h
        exact absurd huw (pushoutInl_ne_pushoutInr hF.nodup (hF.not_mem_outputs e u hu) w)
      · exact ⟨e, rfl⟩)
  refine ⟨hG.nodup.map injV, fun x hx => ?_, fun x hx => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    rw [hdegG]
    exact hG.outDegree_of_mem w hw
  · rcases vertex_cases x with ⟨v, hv, rfl⟩ | ⟨w, rfl⟩
    · -- A vertex of `F` that is not an output is read by hyperedges of `F` only.
      refine (outDegree_map _ (fun _ h => pushoutInl_eq hF.nodup hv h) pushoutInl_fE_injective
        ?_).trans (hF.outDegree_of_not_mem v hv)
      intro x h
      rcases edge_cases x with ⟨e, rfl⟩ | ⟨e, rfl⟩
      · exact ⟨e, rfl⟩
      · rw [Hom.src_fE] at h
        obtain ⟨w, -, hw⟩ := List.mem_map.1 h
        exact absurd hw.symm (pushoutInl_ne_pushoutInr hF.nodup hv w)
    · rw [hdegG]
      exact hG.outDegree_of_not_mem w (mt (hmem w).2 hx)

/-- The composite of acyclic open hypergraphs, the first of which is right-monogamous, is
acyclic. -/
theorem Acyclic.compose_of_rightMonogamous (hF : F.RightMonogamous) (aF : F.Acyclic)
    (aG : G.Acyclic) : (OpenHypergraph.compose F G).Acyclic :=
  aF.compose hF.nodup hF.not_mem_outputs aG

end compose

end OpenHypergraph

/-! ### On morphisms of the category of open hypergraphs -/

namespace Boundary

variable {X Y : Boundary T} {a b : Mono S}

/-- The morphism is the class of a left-monogamous open hypergraph. -/
def IsLeftMonogamous (f : X ⟶ Y) : Prop :=
  Quotient.lift (fun F : OpenHypergraph T X.mono Y.mono => F.LeftMonogamous)
    (fun _ _ h => propext (OpenHypergraph.leftMonogamous_iff_of_equiv h)) f

/-- The morphism is the class of a right-monogamous open hypergraph. -/
def IsRightMonogamous (f : X ⟶ Y) : Prop :=
  Quotient.lift (fun F : OpenHypergraph T X.mono Y.mono => F.RightMonogamous)
    (fun _ _ h => propext (OpenHypergraph.rightMonogamous_iff_of_equiv h)) f

/-- The morphism is the class of a monogamous open hypergraph. -/
def IsMonogamous (f : X ⟶ Y) : Prop :=
  Quotient.lift (fun F : OpenHypergraph T X.mono Y.mono => F.Monogamous)
    (fun _ _ h => propext (OpenHypergraph.monogamous_iff_of_equiv h)) f

@[simp] theorem isLeftMonogamous_homOf (F : OpenHypergraph T a b) :
    IsLeftMonogamous (homOf F) ↔ F.LeftMonogamous := Iff.rfl

@[simp] theorem isRightMonogamous_homOf (F : OpenHypergraph T a b) :
    IsRightMonogamous (homOf F) ↔ F.RightMonogamous := Iff.rfl

@[simp] theorem isMonogamous_homOf (F : OpenHypergraph T a b) :
    IsMonogamous (homOf F) ↔ F.Monogamous := Iff.rfl

/-- The morphisms that are classes of right-monogamous acyclic open hypergraphs: the string
diagrams with merging and units on every sort. They form a wide subcategory. -/
def rightMonogamousAcyclic : MorphismProperty (Boundary T) :=
  fun _ _ f => IsRightMonogamous f ∧ IsAcyclic f

instance : MorphismProperty.IsMultiplicative (rightMonogamousAcyclic (T := T)) where
  id_mem X := ⟨(OpenHypergraph.monogamous_id X.mono).2, OpenHypergraph.acyclic_id X.mono⟩
  comp_mem f g hf hg := by
    induction f using hom_induction with | h F => ?_
    induction g using hom_induction with | h G => ?_
    exact ⟨hf.1.compose hg.1, hf.2.compose_of_rightMonogamous hf.1 hg.2⟩

end Boundary

end Dataflow
