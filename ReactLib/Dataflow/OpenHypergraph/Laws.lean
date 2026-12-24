/-
The laws of open hypergraphs, up to isomorphism: composition and tensor product respect
isomorphism, composition is associative and unital, and the tensor product is associative and
unital.
-/
import Dataflow.OpenHypergraph.Basic

namespace Dataflow

open CategoryTheory Hypergraph

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

noncomputable section

namespace OpenHypergraph

variable {a b c d a' b' c' a'' b'' : Mono S}

/-! ### The legs -/

/-- The left leg lists the inputs. -/
theorem map_finRange_legL (F : OpenHypergraph T a b) :
    (List.finRange a.length).map F.legL.fV = F.inputs :=
  List.ext_getElem (by simp [F.length_inputs]) (fun i _ _ => by simp [legL])

/-- The right leg lists the outputs. -/
theorem map_finRange_legR (F : OpenHypergraph T a b) :
    (List.finRange b.length).map F.legR.fV = F.outputs :=
  List.ext_getElem (by simp [F.length_outputs]) (fun i _ _ => by simp [legR])

/-- An isomorphism of open hypergraphs commutes with the left legs. -/
theorem legL_iso {F G : OpenHypergraph T a b} (e : Iso F G) : F.legL ≫ e.iso.hom = G.legL := by
  ext i
  · have h := List.getElem_of_eq e.inputs_eq (i := i.val) (by simp [F.length_inputs])
    rw [List.getElem_map] at h
    exact h
  · exact i.elim

/-- An isomorphism of open hypergraphs commutes with the right legs. -/
theorem legR_iso {F G : OpenHypergraph T a b} (e : Iso F G) : F.legR ≫ e.iso.hom = G.legR := by
  ext i
  · have h := List.getElem_of_eq e.outputs_eq (i := i.val) (by simp [F.length_outputs])
    rw [List.getElem_map] at h
    exact h
  · exact i.elim

theorem legL_compose (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) :
    (compose F G).legL = F.legL ≫ pushoutInl F.legR G.legL := by
  ext i
  · simp [legL, compose]; rfl
  · exact i.elim

theorem legR_compose (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) :
    (compose F G).legR = G.legR ≫ pushoutInr F.legR G.legL := by
  ext i
  · simp [legR, compose]; rfl
  · exact i.elim

theorem legL_compose_comp (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) {X : Hypergraph T}
    (h : (compose F G).graph ⟶ X) :
    (compose F G).legL ≫ h = F.legL ≫ pushoutInl F.legR G.legL ≫ h := by
  rw [legL_compose, Category.assoc]

theorem legR_compose_comp (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) {X : Hypergraph T}
    (h : (compose F G).graph ⟶ X) :
    (compose F G).legR ≫ h = G.legR ≫ pushoutInr F.legR G.legL ≫ h := by
  rw [legR_compose, Category.assoc]

/-! ### Composition is a pushout -/

/-- The graph of a composite is the pushout of the right leg of the first open hypergraph and
the left leg of the second: the square below is a pushout in the category of hypergraphs.
```
discrete b ──G.legL──▶ G.graph
   │                     │
 F.legR                pushoutInr
   ▼                     ▼
F.graph ──pushoutInl──▶ (compose F G).graph
```
-/
theorem compose_isPushout (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) :
    IsPushout F.legR G.legL (pushoutInl F.legR G.legL) (pushoutInr F.legR G.legL) :=
  Hypergraph.isPushout _ _

/-! ### Composition and tensor product respect isomorphism -/

/-- Composites of isomorphic open hypergraphs are isomorphic. -/
def composeIso {F F' : OpenHypergraph T a b} {G G' : OpenHypergraph T b c} (e : Iso F F')
    (e' : Iso G G') : Iso (compose F G) (compose F' G') where
  iso := pushoutIso e.iso e'.iso (legR_iso e) (legL_iso e')
  inputs_eq := by
    dsimp only [compose]
    rw [pushoutIso_hom, map_map_fV, inl_pushoutMap, ← map_map_fV, e.inputs_eq]
  outputs_eq := by
    dsimp only [compose]
    rw [pushoutIso_hom, map_map_fV, inr_pushoutMap, ← map_map_fV, e'.outputs_eq]

theorem compose_congr {F F' : OpenHypergraph T a b} {G G' : OpenHypergraph T b c} (hF : F ≈ F')
    (hG : G ≈ G') : compose F G ≈ compose F' G' :=
  let ⟨e⟩ := hF
  let ⟨e'⟩ := hG
  ⟨composeIso e e'⟩

/-- Tensor products of isomorphic open hypergraphs are isomorphic. -/
def tensorIso {F F' : OpenHypergraph T a b} {G G' : OpenHypergraph T a' b'} (e : Iso F F')
    (e' : Iso G G') : Iso (tensor F G) (tensor F' G') where
  iso := unionIso e.iso e'.iso
  inputs_eq := by
    dsimp only [tensor]
    rw [List.map_append, map_map_fV, map_map_fV, inl_unionIso_hom, inr_unionIso_hom,
      ← map_map_fV, ← map_map_fV, e.inputs_eq, e'.inputs_eq]
  outputs_eq := by
    dsimp only [tensor]
    rw [List.map_append, map_map_fV, map_map_fV, inl_unionIso_hom, inr_unionIso_hom,
      ← map_map_fV, ← map_map_fV, e.outputs_eq, e'.outputs_eq]

theorem tensor_congr {F F' : OpenHypergraph T a b} {G G' : OpenHypergraph T a' b'} (hF : F ≈ F')
    (hG : G ≈ G') : tensor F G ≈ tensor F' G' :=
  let ⟨e⟩ := hF
  let ⟨e'⟩ := hG
  ⟨tensorIso e e'⟩

/-! ### Units of composition -/

/-- The inverse of the legs of the identity. -/
def idLegInv (a : Mono S) : (id (T := T) a).graph ⟶ discrete a where
  fV i := i
  fE e := e.elim
  vlabel_fV _ := rfl
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

theorem legL_id (a : Mono S) : (id (T := T) a).legL = (id a).legR := rfl

theorem legR_id_idLegInv (a : Mono S) : (id (T := T) a).legR ≫ idLegInv a = 𝟙 _ := by
  refine hom_ext (fun i => ?_) (fun e => e.elim)
  show ((List.finRange a.length)[(i : Fin a.length).val]'(by simp) : Fin a.length) = i
  simp

theorem idLegInv_legR_id (a : Mono S) : idLegInv a ≫ (id (T := T) a).legR = 𝟙 _ := by
  refine hom_ext (fun i => ?_) (fun e => e.elim)
  show ((List.finRange a.length)[(i : Fin a.length).val]'(by simp)
    : Fin a.length) = (i : Fin a.length)
  simp

/-- The legs of the identity are isomorphisms. -/
instance (a : Mono S) : IsIso (id (T := T) a).legR :=
  ⟨⟨idLegInv a, legR_id_idLegInv a, idLegInv_legR_id a⟩⟩

instance (a : Mono S) : IsIso (id (T := T) a).legL :=
  show IsIso (id (T := T) a).legR from inferInstance

theorem inv_legR_id (a : Mono S) : inv (id (T := T) a).legR = idLegInv a :=
  IsIso.inv_eq_of_hom_inv_id (legR_id_idLegInv a)

theorem inv_legL_id (a : Mono S) : inv (id (T := T) a).legL = idLegInv a :=
  IsIso.inv_eq_of_hom_inv_id (legR_id_idLegInv a)

theorem map_idLegInv (a : Mono S) :
    (id (T := T) a).inputs.map (idLegInv a).fV = List.finRange a.length :=
  List.map_id' _

/-- The identity is a left unit of composition. -/
def idCompose (F : OpenHypergraph T a b) : Iso (compose (id a) F) F where
  iso := (pushoutInrIso (id a).legR F.legL).symm
  inputs_eq := by
    dsimp only [compose]
    rw [Iso.symm_hom, map_map_fV, inl_pushoutInrIso_inv, inv_legR_id, ← map_map_fV,
      map_idLegInv, map_finRange_legL]
  outputs_eq := by
    dsimp only [compose]
    rw [Iso.symm_hom, map_map_fV, inr_pushoutInrIso_inv]
    simp

/-- The identity is a right unit of composition. -/
def composeId (F : OpenHypergraph T a b) : Iso (compose F (id b)) F where
  iso := (pushoutInlIso F.legR (id b).legL).symm
  inputs_eq := by
    dsimp only [compose]
    rw [Iso.symm_hom, map_map_fV, inl_pushoutInlIso_inv]
    simp
  outputs_eq := by
    dsimp only [compose]
    rw [Iso.symm_hom, map_map_fV, inr_pushoutInlIso_inv, inv_legL_id, ← map_map_fV]
    rw [show (List.finRange b.length).map (idLegInv (T := T) b).fV = List.finRange b.length from
      List.map_id' _, map_finRange_legR]

/-! ### Associativity of composition -/

section assoc

variable (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) (H : OpenHypergraph T c d)

/-- The map from `(F ; G) ; H` to `F ; (G ; H)`. -/
def assocHom : (compose (compose F G) H).graph ⟶ (compose F (compose G H)).graph :=
  pushoutDesc _ _
    (pushoutDesc F.legR G.legL (pushoutInl F.legR (compose G H).legL)
      (pushoutInl G.legR H.legL ≫ pushoutInr F.legR (compose G H).legL)
      (by rw [pushout_condition, legL_compose_comp]))
    (pushoutInr G.legR H.legL ≫ pushoutInr F.legR (compose G H).legL)
    (by rw [legR_compose_comp, inr_pushoutDesc, pushout_condition_assoc])

/-- The map from `F ; (G ; H)` to `(F ; G) ; H`. -/
def assocInv : (compose F (compose G H)).graph ⟶ (compose (compose F G) H).graph :=
  pushoutDesc _ _
    (pushoutInl F.legR G.legL ≫ pushoutInl (compose F G).legR H.legL)
    (pushoutDesc G.legR H.legL
      (pushoutInr F.legR G.legL ≫ pushoutInl (compose F G).legR H.legL)
      (pushoutInr (compose F G).legR H.legL)
      (by rw [← legR_compose_comp, pushout_condition]))
    (by rw [legL_compose_comp, inl_pushoutDesc, pushout_condition_assoc])

/-- Composition is associative up to isomorphism. -/
def composeAssoc : Iso (compose (compose F G) H) (compose F (compose G H)) where
  iso :=
    { hom := assocHom F G H
      inv := assocInv F G H
      hom_inv_id := by
        refine pushout_hom_ext _ _ (pushout_hom_ext _ _ ?_ ?_) ?_ <;>
          simp [assocHom, assocInv]
      inv_hom_id := by
        refine pushout_hom_ext _ _ ?_ (pushout_hom_ext _ _ ?_ ?_) <;>
          simp [assocHom, assocInv] }
  inputs_eq := by
    dsimp only [compose]
    rw [map_map_fV, map_map_fV]
    simp [assocHom]
  outputs_eq := by
    dsimp only [compose]
    rw [map_map_fV, map_map_fV]
    simp [assocHom]

end assoc

/-! ### Associativity and units of the tensor product -/

/-- The tensor product is associative up to isomorphism. -/
def tensorAssoc (F : OpenHypergraph T a b) (G : OpenHypergraph T a' b')
    (H : OpenHypergraph T a'' b'') :
    Iso ((tensor (tensor F G) H).cast (List.append_assoc _ _ _) (List.append_assoc _ _ _))
      (tensor F (tensor G H)) where
  iso := unionAssoc F.graph G.graph H.graph
  inputs_eq := by
    simp only [cast, tensor, List.map_append, map_map_fV, Category.assoc,
      inl_inl_unionAssoc_hom, inr_inl_unionAssoc_hom, inr_unionAssoc_hom, List.append_assoc]
  outputs_eq := by
    simp only [cast, tensor, List.map_append, map_map_fV, Category.assoc,
      inl_inl_unionAssoc_hom, inr_inl_unionAssoc_hom, inr_unionAssoc_hom, List.append_assoc]

/-- The unique morphism out of the graph of the identity on the empty monomial. -/
def fromIdNil (G : Hypergraph T) : (id (T := T) []).graph ⟶ G where
  fV i := Fin.elim0 i
  fE e := e.elim
  vlabel_fV i := Fin.elim0 i
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

theorem id_nil_inputs : (id (T := T) ([] : Mono S)).inputs = [] := rfl
theorem id_nil_outputs : (id (T := T) ([] : Mono S)).outputs = [] := rfl

theorem fromIdNil_ext {G : Hypergraph T} (f g : (id (T := T) []).graph ⟶ G) : f = g :=
  hom_ext (fun i => Fin.elim0 i) (fun e => e.elim)

/-- The identity on the empty monomial is a left unit of the tensor product. -/
def idNilTensor (F : OpenHypergraph T a b) : Iso (tensor (id []) F) F where
  iso :=
    { hom := desc (fromIdNil F.graph) (𝟙 F.graph)
      inv := inr
      hom_inv_id := union_hom_ext (fromIdNil_ext _ _) (by simp)
      inv_hom_id := by simp }
  inputs_eq := by
    show (F.inputs.map (inr : F.graph ⟶ union (id (T := T) []).graph F.graph).fV).map
      (desc (fromIdNil F.graph) (𝟙 F.graph)).fV = F.inputs
    rw [map_map_fV, inr_desc]
    simp
  outputs_eq := by
    show (F.outputs.map (inr : F.graph ⟶ union (id (T := T) []).graph F.graph).fV).map
      (desc (fromIdNil F.graph) (𝟙 F.graph)).fV = F.outputs
    rw [map_map_fV, inr_desc]
    simp

/-- The identity on the empty monomial is a right unit of the tensor product. -/
def tensorIdNil (F : OpenHypergraph T a b) :
    Iso ((tensor F (id [])).cast (List.append_nil _) (List.append_nil _)) F where
  iso :=
    { hom := desc (𝟙 F.graph) (fromIdNil F.graph)
      inv := inl
      hom_inv_id := union_hom_ext (by simp) (fromIdNil_ext _ _)
      inv_hom_id := by simp }
  inputs_eq := by
    show (F.inputs.map (inl : F.graph ⟶ union F.graph (id (T := T) []).graph).fV ++ []).map
      (desc (𝟙 F.graph) (fromIdNil F.graph)).fV = F.inputs
    simp only [List.append_nil]
    rw [map_map_fV, inl_desc]
    simp
  outputs_eq := by
    show (F.outputs.map (inl : F.graph ⟶ union F.graph (id (T := T) []).graph).fV ++ []).map
      (desc (𝟙 F.graph) (fromIdNil F.graph)).fV = F.outputs
    simp only [List.append_nil]
    rw [map_map_fV, inl_desc]
    simp

/-! ### Interchange of composition and tensor product -/

section interchange

/-- The positions of `b` among those of `b ++ b'`. -/
def discreteInl (b b' : Mono S) : discrete (T := T) b ⟶ discrete (b ++ b') where
  fV i := ⟨i.val, by simp; omega⟩
  fE e := e.elim
  vlabel_fV i := by simp
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

/-- The positions of `b'` among those of `b ++ b'`. -/
def discreteInr (b b' : Mono S) : discrete (T := T) b' ⟶ discrete (b ++ b') where
  fV i := ⟨b.length + i.val, by simp⟩
  fE e := e.elim
  vlabel_fV i := by simp
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

/-- A morphism out of `discrete (b ++ b')` is determined by the positions of `b` and of `b'`. -/
theorem discrete_append_hom_ext {b b' : Mono S} {X : Hypergraph T}
    {f g : discrete (T := T) (b ++ b') ⟶ X}
    (hl : discreteInl b b' ≫ f = discreteInl b b' ≫ g)
    (hr : discreteInr b b' ≫ f = discreteInr b b' ≫ g) : f = g := by
  refine hom_ext (fun ⟨i, hi⟩ => ?_) (fun e => e.elim)
  by_cases h : i < b.length
  · exact congrArg (fun m => m.fV ⟨i, h⟩) hl
  · have h2 : i - b.length < b'.length := by simp at hi; omega
    have hfin : (discreteInr (T := T) b b').fV ⟨i - b.length, h2⟩ = ⟨i, hi⟩ :=
      Fin.ext (by simp [discreteInr]; omega)
    have := congrArg (fun m => m.fV ⟨i - b.length, h2⟩) hr
    simp only [comp_fV, hfin] at this
    exact this

variable (F : OpenHypergraph T a b) (F' : OpenHypergraph T a' b')

@[reassoc]
theorem discreteInl_legR_tensor : discreteInl b b' ≫ (tensor F F').legR = F.legR ≫ inl := by
  refine hom_ext (fun i => ?_) (fun e => e.elim)
  simp only [legR, discreteInl, comp_fV]
  rw [List.getElem_append_left (by simp [F.length_outputs])]
  simp
  rfl

@[reassoc]
theorem discreteInr_legR_tensor : discreteInr b b' ≫ (tensor F F').legR = F'.legR ≫ inr := by
  refine hom_ext (fun i => ?_) (fun e => e.elim)
  simp only [legR, discreteInr, comp_fV]
  rw [List.getElem_append_right (by simp [F.length_outputs])]
  simp [F.length_outputs]
  rfl

@[reassoc]
theorem discreteInl_legL_tensor : discreteInl a a' ≫ (tensor F F').legL = F.legL ≫ inl := by
  refine hom_ext (fun i => ?_) (fun e => e.elim)
  simp only [legL, discreteInl, comp_fV]
  rw [List.getElem_append_left (by simp [F.length_inputs])]
  simp
  rfl

@[reassoc]
theorem discreteInr_legL_tensor : discreteInr a a' ≫ (tensor F F').legL = F'.legL ≫ inr := by
  refine hom_ext (fun i => ?_) (fun e => e.elim)
  simp only [legL, discreteInr, comp_fV]
  rw [List.getElem_append_right (by simp [F.length_inputs])]
  simp [F.length_inputs]
  rfl

variable (G : OpenHypergraph T b c) (G' : OpenHypergraph T b' c')

/-- The map from `(F ⊗ F') ; (G ⊗ G')` to `(F ; G) ⊗ (F' ; G')`. -/
def interchangeHom :
    (compose (tensor F F') (tensor G G')).graph ⟶ (tensor (compose F G) (compose F' G')).graph :=
  pushoutDesc _ _
    (desc (pushoutInl F.legR G.legL ≫ inl) (pushoutInl F'.legR G'.legL ≫ inr))
    (desc (pushoutInr F.legR G.legL ≫ inl) (pushoutInr F'.legR G'.legL ≫ inr))
    (discrete_append_hom_ext
      (by rw [discreteInl_legR_tensor_assoc, discreteInl_legL_tensor_assoc, inl_desc, inl_desc,
        pushout_condition_assoc])
      (by rw [discreteInr_legR_tensor_assoc, discreteInr_legL_tensor_assoc, inr_desc, inr_desc,
        pushout_condition_assoc]))

/-- The map from `(F ; G) ⊗ (F' ; G')` to `(F ⊗ F') ; (G ⊗ G')`. -/
def interchangeInv :
    (tensor (compose F G) (compose F' G')).graph ⟶ (compose (tensor F F') (tensor G G')).graph :=
  desc
    (pushoutDesc F.legR G.legL
      (inl ≫ pushoutInl (tensor F F').legR (tensor G G').legL)
      (inl ≫ pushoutInr (tensor F F').legR (tensor G G').legL)
      (by rw [← discreteInl_legR_tensor_assoc (F' := F'), pushout_condition,
        discreteInl_legL_tensor_assoc]))
    (pushoutDesc F'.legR G'.legL
      (inr ≫ pushoutInl (tensor F F').legR (tensor G G').legL)
      (inr ≫ pushoutInr (tensor F F').legR (tensor G G').legL)
      (by rw [← discreteInr_legR_tensor_assoc (F := F), pushout_condition,
        discreteInr_legL_tensor_assoc]))

/-- Composition and tensor product interchange up to isomorphism. -/
def interchange :
    Iso (compose (tensor F F') (tensor G G')) (tensor (compose F G) (compose F' G')) where
  iso :=
    { hom := interchangeHom F F' G G'
      inv := interchangeInv F F' G G'
      hom_inv_id := by
        refine pushout_hom_ext _ _ (union_hom_ext ?_ ?_) (union_hom_ext ?_ ?_) <;>
          simp [interchangeHom, interchangeInv]
      inv_hom_id := by
        refine union_hom_ext (pushout_hom_ext _ _ ?_ ?_) (pushout_hom_ext _ _ ?_ ?_) <;>
          simp [interchangeHom, interchangeInv] }
  inputs_eq := by
    simp only [compose, tensor, List.map_append, map_map_fV, Category.assoc, interchangeHom,
      inl_pushoutDesc, inl_desc, inr_desc]
  outputs_eq := by
    simp only [compose, tensor, List.map_append, map_map_fV, Category.assoc, interchangeHom,
      inr_pushoutDesc, inl_desc, inr_desc]

end interchange

end OpenHypergraph

end

end Dataflow
