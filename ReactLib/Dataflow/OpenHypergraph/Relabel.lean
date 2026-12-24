/-
Relabelling hypergraphs and open hypergraphs along a morphism of theories.

A morphism of theories `φ : T → T'` maps sorts to sorts and operations to operations, preserving
their types. Relabelling an open hypergraph over `T` along `φ` keeps its shape (vertices,
hyperedges, sources, targets, interfaces) and replaces every label by its image. It preserves
composition and tensor products up to isomorphism, and the generators, and so it is a functor
on the category of open hypergraphs, which preserves right-monogamy and acyclicity.
-/
import Dataflow.OpenHypergraph.Monogamy

namespace Dataflow

open CategoryTheory Hypergraph

universe u v

variable {S S' : Type} {Op : Type u} {Op' : Type v} {T : Theory S Op} {T' : Theory S' Op'}

namespace Hypergraph

/-- The hypergraph `G` with every label replaced by its image along `φ`. -/
def relabel (φ : Theory.Hom T T') (G : Hypergraph T) : Hypergraph T' where
  V := G.V
  E := G.E
  vlabel v := φ.sort (G.vlabel v)
  elabel e := φ.op (G.elabel e)
  src := G.src
  tgt := G.tgt
  src_typed e := by rw [φ.dom_op, ← G.src_typed e, List.map_map]; rfl
  tgt_typed e := by rw [φ.cod_op, ← G.tgt_typed e, List.map_map]; rfl

/-- A morphism of hypergraphs, between their relabellings. -/
def relabelMap (φ : Theory.Hom T T') {G H : Hypergraph T} (f : G ⟶ H) :
    G.relabel φ ⟶ H.relabel φ where
  fV := f.fV
  fE := f.fE
  vlabel_fV v := congrArg φ.sort (f.vlabel_fV v)
  elabel_fE e := congrArg φ.op (f.elabel_fE e)
  src_fE := f.src_fE
  tgt_fE := f.tgt_fE

@[simp] theorem relabelMap_fV (φ : Theory.Hom T T') {G H : Hypergraph T} (f : G ⟶ H) :
    (relabelMap φ f).fV = f.fV := rfl

@[simp] theorem relabelMap_fE (φ : Theory.Hom T T') {G H : Hypergraph T} (f : G ⟶ H) :
    (relabelMap φ f).fE = f.fE := rfl

/-- Relabelling is a functor. -/
def relabelFunctor (φ : Theory.Hom T T') : Hypergraph T ⥤ Hypergraph T' where
  obj := relabel φ
  map := relabelMap φ

/-- Relabelling keeps adjacency, and so acyclicity. -/
theorem Acyclic.relabel (φ : Theory.Hom T T') {G : Hypergraph T} (h : G.Acyclic) :
    (G.relabel φ).Acyclic := h

end Hypergraph

namespace OpenHypergraph

variable {a b c a' b' : Mono S}

/-- Two open hypergraphs are isomorphic as soon as a morphism of their hypergraphs, bijective on
vertices and on hyperedges, maps the interfaces of one to those of the other. -/
theorem equiv_of_bijective {F G : OpenHypergraph T a b} (f : F.graph ⟶ G.graph)
    (hV : Function.Bijective f.fV) (hE : Function.Bijective f.fE)
    (hin : F.inputs.map f.fV = G.inputs) (hout : F.outputs.map f.fV = G.outputs) : F ≈ G :=
  haveI := isIso_of_bijective f hV hE
  ⟨⟨asIso f, hin, hout⟩⟩

/-- The open hypergraph `F` with every label replaced by its image along `φ`. -/
def relabel (φ : Theory.Hom T T') (F : OpenHypergraph T a b) :
    OpenHypergraph T' (a.map φ.sort) (b.map φ.sort) where
  graph := F.graph.relabel φ
  inputs := F.inputs
  outputs := F.outputs
  inputs_typed :=
    (List.map_map (g := φ.sort) (f := F.graph.vlabel) (l := F.inputs)).symm.trans
      (congrArg _ F.inputs_typed)
  outputs_typed :=
    (List.map_map (g := φ.sort) (f := F.graph.vlabel) (l := F.outputs)).symm.trans
      (congrArg _ F.outputs_typed)

variable (φ : Theory.Hom T T')

/-- Relabelling respects isomorphism. -/
theorem relabel_congr {F G : OpenHypergraph T a b} (h : F ≈ G) : F.relabel φ ≈ G.relabel φ := by
  obtain ⟨e⟩ := h
  exact ⟨⟨(relabelFunctor φ).mapIso e.iso, e.inputs_eq, e.outputs_eq⟩⟩

/-! ### Relabelling preserves the predicates -/

theorem RightMonogamous.relabel {F : OpenHypergraph T a b} (h : F.RightMonogamous) :
    (F.relabel φ).RightMonogamous := ⟨h.1, h.2, h.3⟩

theorem LeftMonogamous.relabel {F : OpenHypergraph T a b} (h : F.LeftMonogamous) :
    (F.relabel φ).LeftMonogamous := ⟨h.1, h.2, h.3⟩

theorem Acyclic.relabel {F : OpenHypergraph T a b} (h : F.Acyclic) : (F.relabel φ).Acyclic := h

/-! ### Relabelling preserves the generators -/

/-- `List.finRange`, cast along an equality of lengths. -/
@[simp] theorem map_finRange_cast {α : Type*} {n m : ℕ} (h : n = m) (f : Fin m → α) :
    (List.finRange n).map (fun i => f (Fin.cast h i)) = (List.finRange m).map f := by
  subst h; simp

theorem map_sumMap_finRange {n m n' m' : ℕ} (h : n = n') (h' : m = m') :
    (List.map Sum.inl (List.finRange n) ++ List.map Sum.inr (List.finRange m)).map
      (Sum.map (Fin.cast h) (Fin.cast h')) =
    List.map Sum.inl (List.finRange n') ++ List.map Sum.inr (List.finRange m') := by
  subst h; subst h'; simp [List.map_map, Function.comp_def]

theorem map_sumMap_finRange' {n m n' m' : ℕ} (h : n = n') (h' : m = m') :
    (List.map Sum.inr (List.finRange m) ++ List.map Sum.inl (List.finRange n)).map
      (Sum.map (Fin.cast h) (Fin.cast h')) =
    List.map Sum.inr (List.finRange m') ++ List.map Sum.inl (List.finRange n') := by
  subst h; subst h'; simp [List.map_map, Function.comp_def]

@[simp] theorem coe_finCongr {n m : ℕ} (h : n = m) : ⇑(finCongr h) = Fin.cast h := rfl

@[simp] theorem map_finRange_cast' {n m : ℕ} (h : n = m) :
    (List.finRange n).map (Fin.cast h) = List.finRange m := by
  subst h; simp

theorem relabel_id (a : Mono S) : (id (T := T) a).relabel φ ≈ id (a.map φ.sort) :=
  equiv_of_bijective
    { fV := finCongr (List.length_map _).symm
      fE := _root_.id
      vlabel_fV := fun i => by simp only [relabel, Hypergraph.relabel, coe_finCongr]; simp; rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    ((finCongr _).bijective) Function.bijective_id
    (by simp only [relabel, coe_finCongr]; exact map_finRange_cast' _)
    (by simp only [relabel, coe_finCongr]; exact map_finRange_cast' _)

/-- Relabelling the symmetry gives the symmetry of the images. -/
theorem relabel_swap (a b : Mono S) :
    ((swap (T := T) a b).relabel φ).cast (List.map_append ..) (List.map_append ..) ≈
      swap (a.map φ.sort) (b.map φ.sort) :=
  equiv_of_bijective
    { fV := Sum.map (finCongr (List.length_map _).symm) (finCongr (List.length_map _).symm)
      fE := _root_.id
      vlabel_fV := by
        rintro (i | i) <;> simp only [relabel, Hypergraph.relabel, coe_finCongr] <;> simp
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    (Function.Bijective.sumMap ((finCongr _).bijective) ((finCongr _).bijective))
    Function.bijective_id
    (map_sumMap_finRange (List.length_map _).symm (List.length_map _).symm)
    (map_sumMap_finRange' (List.length_map _).symm (List.length_map _).symm)

theorem relabel_merge (s : S) : (merge (T := T) s).relabel φ ≈ merge (φ.sort s) :=
  equiv_of_bijective
    { fV := _root_.id
      fE := _root_.id
      vlabel_fV := fun _ => rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    Function.bijective_id Function.bijective_id rfl rfl

theorem relabel_unit (s : S) : (unit (T := T) s).relabel φ ≈ unit (φ.sort s) :=
  equiv_of_bijective
    { fV := _root_.id
      fE := _root_.id
      vlabel_fV := fun _ => rfl
      elabel_fE := fun e => e.elim
      src_fE := fun e => e.elim
      tgt_fE := fun e => e.elim }
    Function.bijective_id Function.bijective_id rfl rfl

/-- Relabelling a box gives the box of the image of its operation. -/
theorem relabel_box (o : Op) :
    (box (T := T) o).relabel φ ≈ (box (φ.op o)).cast (φ.dom_op o) (φ.cod_op o) := by
  have hd : (T.dom o).length = (T'.dom (φ.op o)).length := by simp [φ.dom_op]
  have hc : (T.cod o).length = (T'.cod (φ.op o)).length := by simp [φ.cod_op]
  refine equiv_of_bijective
    { fV := Sum.map (finCongr hd) (finCongr hc)
      fE := _root_.id
      vlabel_fV := ?_
      elabel_fE := fun _ => rfl
      src_fE := fun _ => ?_
      tgt_fE := fun _ => ?_ }
    (Function.Bijective.sumMap ((finCongr _).bijective) ((finCongr _).bijective))
    Function.bijective_id ?_ ?_
  · rintro (i | i)
    · show (T'.dom (φ.op o))[(finCongr hd i : ℕ)] = φ.sort (T.dom o)[(i : ℕ)]
      simp [φ.dom_op]
    · show (T'.cod (φ.op o))[(finCongr hc i : ℕ)] = φ.sort (T.cod o)[(i : ℕ)]
      simp [φ.cod_op]
  all_goals
    simp [box, boxGraph, relabel, Hypergraph.relabel, List.map_map, Function.comp_def]

/-! ### Relabelling preserves composition and tensor products -/

section compose

variable (F : OpenHypergraph T a b) (G : OpenHypergraph T b c)

/-- The two legs of the composite, relabelled, agree on the glued interface. -/
theorem relabel_pushout_condition :
    (F.relabel φ).legR ≫ relabelMap φ (pushoutInl F.legR G.legL) =
      (G.relabel φ).legL ≫ relabelMap φ (pushoutInr F.legR G.legL) := by
  ext i
  · exact Quot.sound ⟨Fin.cast (List.length_map _) i, rfl, rfl⟩
  · exact i.elim

/-- From the composite of the relabellings to the relabelling of the composite. -/
def relabelComposeHom :
    (compose (F.relabel φ) (G.relabel φ)).graph ⟶ (compose F G).graph.relabel φ :=
  pushoutDesc _ _ (relabelMap φ (pushoutInl F.legR G.legL))
    (relabelMap φ (pushoutInr F.legR G.legL)) (relabel_pushout_condition φ F G)

/-- From the relabelling of the composite to the composite of the relabellings. -/
def relabelComposeInv :
    (compose F G).graph.relabel φ ⟶ (compose (F.relabel φ) (G.relabel φ)).graph where
  fV := Quot.lift (Sum.elim (pushoutInl (F.relabel φ).legR (G.relabel φ).legL).fV
      (pushoutInr (F.relabel φ).legR (G.relabel φ).legL).fV) (by
    rintro _ _ ⟨k, rfl, rfl⟩
    exact Quot.sound ⟨Fin.cast (List.length_map _).symm k, rfl, rfl⟩)
  fE := Quot.lift (Sum.elim (pushoutInl (F.relabel φ).legR (G.relabel φ).legL).fE
      (pushoutInr (F.relabel φ).legR (G.relabel φ).legL).fE) (by
    rintro _ _ ⟨k, -, -⟩
    exact k.elim)
  vlabel_fV := by rintro ⟨v | v⟩ <;> rfl
  elabel_fE := by rintro ⟨e | e⟩ <;> rfl
  src_fE := by
    rintro ⟨e | e⟩
    · show List.map (Quot.mk _) (List.map Sum.inl (F.graph.src e)) =
        List.map _ (List.map (Quot.mk _) (List.map Sum.inl (F.graph.src e)))
      generalize F.graph.src e = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (List.cons _) ih
    · show List.map (Quot.mk _) (List.map Sum.inr (G.graph.src e)) =
        List.map _ (List.map (Quot.mk _) (List.map Sum.inr (G.graph.src e)))
      generalize G.graph.src e = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (List.cons _) ih
  tgt_fE := by
    rintro ⟨e | e⟩
    · show List.map (Quot.mk _) (List.map Sum.inl (F.graph.tgt e)) =
        List.map _ (List.map (Quot.mk _) (List.map Sum.inl (F.graph.tgt e)))
      generalize F.graph.tgt e = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (List.cons _) ih
    · show List.map (Quot.mk _) (List.map Sum.inr (G.graph.tgt e)) =
        List.map _ (List.map (Quot.mk _) (List.map Sum.inr (G.graph.tgt e)))
      generalize G.graph.tgt e = l
      induction l with
      | nil => rfl
      | cons x l ih => exact congrArg (List.cons _) ih

/-- Relabelling preserves composition. -/
theorem relabel_compose :
    compose (F.relabel φ) (G.relabel φ) ≈ (compose F G).relabel φ := by
  refine ⟨⟨⟨relabelComposeHom φ F G, relabelComposeInv φ F G, ?_, ?_⟩, ?_, ?_⟩⟩
  · exact pushout_hom_ext _ _ (by ext x <;> rfl) (by ext x <;> rfl)
  · ext x
    · induction x using Quot.ind with | mk x => rcases x with v | v <;> rfl
    · induction x using Quot.ind with | mk x => rcases x with e | e <;> rfl
  · show List.map _ (List.map _ F.inputs) = List.map _ F.inputs
    generalize F.inputs = l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (List.cons _) ih
  · show List.map _ (List.map _ G.outputs) = List.map _ G.outputs
    generalize G.outputs = l
    induction l with
    | nil => rfl
    | cons x l ih => exact congrArg (List.cons _) ih

end compose

/-- Relabelling preserves tensor products. -/
theorem relabel_tensor (F : OpenHypergraph T a b) (G : OpenHypergraph T a' b') :
    ((tensor F G).relabel φ).cast (List.map_append ..) (List.map_append ..) ≈
      tensor (F.relabel φ) (G.relabel φ) :=
  equiv_of_bijective
    { fV := _root_.id
      fE := _root_.id
      vlabel_fV := by rintro (v | v) <;> rfl
      elabel_fE := by rintro (e | e) <;> rfl
      src_fE := fun _ => (List.map_id _).symm
      tgt_fE := fun _ => (List.map_id _).symm }
    Function.bijective_id Function.bijective_id (List.map_id _) (List.map_id _)

end OpenHypergraph

end Dataflow
