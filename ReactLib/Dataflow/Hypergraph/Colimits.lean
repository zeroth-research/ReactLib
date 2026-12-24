/-
Colimits of hypergraphs: the empty hypergraph, disjoint unions, quotients, coequalizers and
pushouts.

Each construction is elementary, with its universal property proved directly; the Mathlib
statements (`IsInitial`, `IsColimit`, `IsPushout`) are derived from them.
-/
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Shapes.IsTerminal
import Dataflow.Hypergraph.Basic

namespace Dataflow

open CategoryTheory Limits

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

namespace Hypergraph

/-! ### The empty hypergraph -/

/-- The empty hypergraph: no vertices and no hyperedges. -/
def empty : Hypergraph T where
  V := Empty
  E := Empty
  vlabel v := v.elim
  elabel e := e.elim
  src e := e.elim
  tgt e := e.elim
  src_typed e := e.elim
  tgt_typed e := e.elim

/-- The unique morphism out of the empty hypergraph. -/
def fromEmpty (G : Hypergraph T) : empty ⟶ G where
  fV v := v.elim
  fE e := e.elim
  vlabel_fV v := v.elim
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

instance (G : Hypergraph T) : Unique (empty ⟶ G) where
  default := fromEmpty G
  uniq _ := hom_ext (fun v => v.elim) (fun e => e.elim)

/-- The empty hypergraph is initial. -/
def isInitialEmpty : IsInitial (empty : Hypergraph T) := IsInitial.ofUnique _

/-! ### Disjoint unions -/

/-- The disjoint union of `G` and `H`: the vertices and hyperedges of either, side by side. -/
def union (G H : Hypergraph T) : Hypergraph T where
  V := G.V ⊕ H.V
  E := G.E ⊕ H.E
  vlabel := Sum.elim G.vlabel H.vlabel
  elabel := Sum.elim G.elabel H.elabel
  src := Sum.elim (fun e => (G.src e).map .inl) (fun e => (H.src e).map .inr)
  tgt := Sum.elim (fun e => (G.tgt e).map .inl) (fun e => (H.tgt e).map .inr)
  src_typed := by rintro (e | e) <;> simp [List.map_map, Hypergraph.src_typed]
  tgt_typed := by rintro (e | e) <;> simp [List.map_map, Hypergraph.tgt_typed]

section union

variable {G H K : Hypergraph T}

/-- The inclusion of the left summand. -/
def inl : G ⟶ union G H where
  fV := .inl
  fE := .inl
  vlabel_fV _ := rfl
  elabel_fE _ := rfl
  src_fE _ := rfl
  tgt_fE _ := rfl

/-- The inclusion of the right summand. -/
def inr : H ⟶ union G H where
  fV := .inr
  fE := .inr
  vlabel_fV _ := rfl
  elabel_fE _ := rfl
  src_fE _ := rfl
  tgt_fE _ := rfl

@[simp] theorem inl_fV (v : G.V) : (inl : G ⟶ union G H).fV v = .inl v := rfl
@[simp] theorem inl_fE (e : G.E) : (inl : G ⟶ union G H).fE e = .inl e := rfl
@[simp] theorem inr_fV (v : H.V) : (inr : H ⟶ union G H).fV v = .inr v := rfl
@[simp] theorem inr_fE (e : H.E) : (inr : H ⟶ union G H).fE e = .inr e := rfl

/-- The morphism out of a disjoint union given by a morphism out of each summand. -/
def desc (f : G ⟶ K) (g : H ⟶ K) : union G H ⟶ K where
  fV := Sum.elim f.fV g.fV
  fE := Sum.elim f.fE g.fE
  vlabel_fV := by rintro (v | v) <;> simp [union]
  elabel_fE := by rintro (e | e) <;> simp [union]
  src_fE := by rintro (e | e) <;> simp [union, List.map_map]
  tgt_fE := by rintro (e | e) <;> simp [union, List.map_map]

@[simp] theorem desc_fV_inl (f : G ⟶ K) (g : H ⟶ K) (v : G.V) :
    (desc f g).fV (.inl v) = f.fV v := rfl
@[simp] theorem desc_fV_inr (f : G ⟶ K) (g : H ⟶ K) (v : H.V) :
    (desc f g).fV (.inr v) = g.fV v := rfl
@[simp] theorem desc_fE_inl (f : G ⟶ K) (g : H ⟶ K) (e : G.E) :
    (desc f g).fE (.inl e) = f.fE e := rfl
@[simp] theorem desc_fE_inr (f : G ⟶ K) (g : H ⟶ K) (e : H.E) :
    (desc f g).fE (.inr e) = g.fE e := rfl

@[reassoc (attr := simp)]
theorem inl_desc (f : G ⟶ K) (g : H ⟶ K) : inl ≫ desc f g = f := rfl

@[reassoc (attr := simp)]
theorem inr_desc (f : G ⟶ K) (g : H ⟶ K) : inr ≫ desc f g = g := rfl

/-- Two morphisms out of a disjoint union are equal if they agree on both summands. -/
theorem union_hom_ext {f g : union G H ⟶ K} (hl : inl ≫ f = inl ≫ g) (hr : inr ≫ f = inr ≫ g) :
    f = g := by
  ext x
  · rcases x with v | v
    · exact congrArg (fun m => m.fV v) hl
    · exact congrArg (fun m => m.fV v) hr
  · rcases x with e | e
    · exact congrArg (fun m => m.fE e) hl
    · exact congrArg (fun m => m.fE e) hr

/-- The disjoint union, as a binary cofan. -/
def unionCofan (G H : Hypergraph T) : BinaryCofan G H := BinaryCofan.mk inl inr

/-- The disjoint union is a coproduct. -/
def unionIsColimit (G H : Hypergraph T) : IsColimit (unionCofan G H) :=
  BinaryCofan.IsColimit.mk _ desc (fun _ _ => rfl) (fun _ _ => rfl)
    (fun f g m hl hr => union_hom_ext (by simpa [unionCofan] using hl)
      (by simpa [unionCofan] using hr))

end union

/-! ### Quotients -/

/-- A congruence on a hypergraph: relations on its vertices and on its hyperedges that relate
only vertices of one sort, and only hyperedges of one operation whose sources and targets are
related, position by position, up to the relation on vertices. -/
structure Congruence (G : Hypergraph T) where
  /-- The relation on vertices. -/
  rV : G.V → G.V → Prop
  /-- The relation on hyperedges. -/
  rE : G.E → G.E → Prop
  vlabel_eq : ∀ a b, rV a b → G.vlabel a = G.vlabel b
  elabel_eq : ∀ e e', rE e e' → G.elabel e = G.elabel e'
  src_eq : ∀ e e', rE e e' → (G.src e).map (Quot.mk rV) = (G.src e').map (Quot.mk rV)
  tgt_eq : ∀ e e', rE e e' → (G.tgt e).map (Quot.mk rV) = (G.tgt e').map (Quot.mk rV)

/-- The quotient of `G` by a congruence: related vertices are made one, and so are related
hyperedges, and so are, by transitivity, vertices or hyperedges related by a chain. -/
def quotient (G : Hypergraph T) (c : Congruence G) : Hypergraph T where
  V := Quot c.rV
  E := Quot c.rE
  vlabel := Quot.lift G.vlabel c.vlabel_eq
  elabel := Quot.lift G.elabel c.elabel_eq
  src := Quot.lift (fun e => (G.src e).map (Quot.mk c.rV)) c.src_eq
  tgt := Quot.lift (fun e => (G.tgt e).map (Quot.mk c.rV)) c.tgt_eq
  src_typed := by
    rintro ⟨e⟩
    simpa [List.map_map, Function.comp_def] using G.src_typed e
  tgt_typed := by
    rintro ⟨e⟩
    simpa [List.map_map, Function.comp_def] using G.tgt_typed e

section quotient

variable {G K : Hypergraph T} (c : Congruence G)

/-- The quotient map. -/
def π : G ⟶ G.quotient c where
  fV := Quot.mk _
  fE := Quot.mk _
  vlabel_fV _ := rfl
  elabel_fE _ := rfl
  src_fE _ := rfl
  tgt_fE _ := rfl

@[simp] theorem π_fV (v : G.V) : (π c).fV v = Quot.mk _ v := rfl
@[simp] theorem π_fE (e : G.E) : (π c).fE e = Quot.mk _ e := rfl

/-- A morphism out of `G` that identifies related vertices and related hyperedges factors
through the quotient. -/
def lift (f : G ⟶ K) (hV : ∀ a b, c.rV a b → f.fV a = f.fV b)
    (hE : ∀ e e', c.rE e e' → f.fE e = f.fE e') : G.quotient c ⟶ K where
  fV := Quot.lift f.fV hV
  fE := Quot.lift f.fE hE
  vlabel_fV := by rintro ⟨v⟩; simp [quotient]
  elabel_fE := by rintro ⟨e⟩; simp [quotient]
  src_fE := by rintro ⟨e⟩; simp [quotient, List.map_map, Function.comp_def]
  tgt_fE := by rintro ⟨e⟩; simp [quotient, List.map_map, Function.comp_def]

@[reassoc (attr := simp)]
theorem π_lift (f : G ⟶ K) (hV) (hE) : π c ≫ lift c f hV hE = f := rfl

/-- Two morphisms out of a quotient are equal if they agree after the quotient map. -/
theorem quotient_hom_ext {f g : G.quotient c ⟶ K} (h : π c ≫ f = π c ≫ g) : f = g := by
  ext x
  · induction x using Quot.ind with
    | mk v => exact congrArg (fun m => m.fV v) h
  · induction x using Quot.ind with
    | mk e => exact congrArg (fun m => m.fE e) h

end quotient

/-! ### Coequalizers -/

section coequalizer

variable {K G X : Hypergraph T} (f g : K ⟶ G)

/-- The congruence generated by a parallel pair: the image of each vertex, and of each
hyperedge, under `f` is related to its image under `g`. -/
def coequalizerCongruence : Congruence G where
  rV a b := ∃ k, f.fV k = a ∧ g.fV k = b
  rE e e' := ∃ k, f.fE k = e ∧ g.fE k = e'
  vlabel_eq := by rintro _ _ ⟨k, rfl, rfl⟩; simp
  elabel_eq := by rintro _ _ ⟨k, rfl, rfl⟩; simp
  src_eq := by
    rintro _ _ ⟨k, rfl, rfl⟩
    simp only [Hom.src_fE, List.map_map]
    exact List.map_congr_left fun v _ => Quot.sound ⟨v, rfl, rfl⟩
  tgt_eq := by
    rintro _ _ ⟨k, rfl, rfl⟩
    simp only [Hom.tgt_fE, List.map_map]
    exact List.map_congr_left fun v _ => Quot.sound ⟨v, rfl, rfl⟩

/-- The coequalizer of a parallel pair: the quotient by the congruence it generates. -/
def coequalizer : Hypergraph T := G.quotient (coequalizerCongruence f g)

/-- The quotient map onto the coequalizer. -/
def coequalizerπ : G ⟶ coequalizer f g := π _

@[reassoc]
theorem coequalizer_condition : f ≫ coequalizerπ f g = g ≫ coequalizerπ f g := by
  ext x
  · exact Quot.sound ⟨x, rfl, rfl⟩
  · exact Quot.sound ⟨x, rfl, rfl⟩

/-- The morphism out of the coequalizer given by a morphism that coequalizes `f` and `g`. -/
def coequalizerDesc (h : G ⟶ X) (w : f ≫ h = g ≫ h) : coequalizer f g ⟶ X :=
  lift _ h
    (by rintro _ _ ⟨k, rfl, rfl⟩; exact congrArg (fun m => m.fV k) w)
    (by rintro _ _ ⟨k, rfl, rfl⟩; exact congrArg (fun m => m.fE k) w)

@[reassoc (attr := simp)]
theorem coequalizerπ_desc (h : G ⟶ X) (w : f ≫ h = g ≫ h) :
    coequalizerπ f g ≫ coequalizerDesc f g h w = h := rfl

theorem coequalizer_hom_ext {a b : coequalizer f g ⟶ X}
    (h : coequalizerπ f g ≫ a = coequalizerπ f g ≫ b) : a = b :=
  quotient_hom_ext _ h

/-- The coequalizer, as a cofork. -/
def coequalizerCofork : Cofork f g := Cofork.ofπ (coequalizerπ f g) (coequalizer_condition f g)

/-- The coequalizer is a colimit. -/
def coequalizerIsColimit : IsColimit (coequalizerCofork f g) :=
  Cofork.IsColimit.mk _ (fun s => coequalizerDesc f g s.π s.condition)
    (fun s => by simp [coequalizerCofork])
    (fun s m hm => coequalizer_hom_ext f g (by simpa [coequalizerCofork] using hm))

end coequalizer

/-! ### Pushouts -/

section pushout

variable {K G H X : Hypergraph T} (f : K ⟶ G) (g : K ⟶ H)

/-- The pushout of a span: the disjoint union of the two legs' codomains, with the image of each
part of `K` under `f` glued to its image under `g`. -/
abbrev pushout : Hypergraph T := coequalizer (f ≫ inl) (g ≫ inr)

/-- The inclusion of `G` into the pushout. -/
def pushoutInl : G ⟶ pushout f g := inl ≫ coequalizerπ _ _

/-- The inclusion of `H` into the pushout. -/
def pushoutInr : H ⟶ pushout f g := inr ≫ coequalizerπ _ _

@[simp] theorem pushoutInl_fV (v : G.V) :
    (pushoutInl f g).fV v = Quot.mk _ (.inl v) := rfl
@[simp] theorem pushoutInr_fV (v : H.V) :
    (pushoutInr f g).fV v = Quot.mk _ (.inr v) := rfl
@[simp] theorem pushoutInl_fE (e : G.E) :
    (pushoutInl f g).fE e = Quot.mk _ (.inl e) := rfl
@[simp] theorem pushoutInr_fE (e : H.E) :
    (pushoutInr f g).fE e = Quot.mk _ (.inr e) := rfl

@[reassoc]
theorem pushout_condition : f ≫ pushoutInl f g = g ≫ pushoutInr f g := by
  ext x
  · exact Quot.sound ⟨x, rfl, rfl⟩
  · exact Quot.sound ⟨x, rfl, rfl⟩

/-- The morphism out of the pushout given by morphisms out of `G` and `H` that agree on `K`. -/
def pushoutDesc (h : G ⟶ X) (k : H ⟶ X) (w : f ≫ h = g ≫ k) : pushout f g ⟶ X :=
  coequalizerDesc _ _ (desc h k) (by simpa using w)

@[reassoc (attr := simp)]
theorem inl_pushoutDesc (h : G ⟶ X) (k : H ⟶ X) (w : f ≫ h = g ≫ k) :
    pushoutInl f g ≫ pushoutDesc f g h k w = h := rfl

@[reassoc (attr := simp)]
theorem inr_pushoutDesc (h : G ⟶ X) (k : H ⟶ X) (w : f ≫ h = g ≫ k) :
    pushoutInr f g ≫ pushoutDesc f g h k w = k := rfl

/-- Two morphisms out of a pushout are equal if they agree on both inclusions. -/
theorem pushout_hom_ext {a b : pushout f g ⟶ X} (hl : pushoutInl f g ≫ a = pushoutInl f g ≫ b)
    (hr : pushoutInr f g ≫ a = pushoutInr f g ≫ b) : a = b :=
  coequalizer_hom_ext _ _ (union_hom_ext
    ((Category.assoc _ _ _).symm.trans (hl.trans (Category.assoc _ _ _)))
    ((Category.assoc _ _ _).symm.trans (hr.trans (Category.assoc _ _ _))))

/-- The pushout, as a pushout cocone. -/
def pushoutCocone : PushoutCocone f g :=
  PushoutCocone.mk (pushoutInl f g) (pushoutInr f g) (pushout_condition f g)

/-- The pushout is a colimit. -/
def pushoutIsColimit : IsColimit (pushoutCocone f g) :=
  PushoutCocone.IsColimit.mk (pushout_condition f g)
    (fun s => pushoutDesc f g s.inl s.inr s.condition)
    (fun _ => rfl) (fun _ => rfl)
    (fun s m hl hr => pushout_hom_ext f g (by simpa using hl) (by simpa using hr))

/-- The square of a span and its pushout is a pushout square. -/
theorem isPushout : IsPushout f g (pushoutInl f g) (pushoutInr f g) :=
  IsPushout.of_isColimit (pushoutIsColimit f g)

end pushout

/-! ### Functoriality and isomorphisms -/

section functoriality

variable {K G H G' H' X : Hypergraph T}

/-- Mapping a list of vertices along two morphisms is mapping it along their composite. -/
theorem map_map_fV (f : G ⟶ H) (g : H ⟶ X) (l : List G.V) :
    (l.map f.fV).map g.fV = l.map (f ≫ g).fV := by
  simp [List.map_map]

/-- Isomorphic summands have isomorphic disjoint unions. -/
def unionIso (α : G ≅ G') (β : H ≅ H') : union G H ≅ union G' H' where
  hom := desc (α.hom ≫ inl) (β.hom ≫ inr)
  inv := desc (α.inv ≫ inl) (β.inv ≫ inr)
  hom_inv_id := union_hom_ext (by simp) (by simp)
  inv_hom_id := union_hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
theorem inl_unionIso_hom (α : G ≅ G') (β : H ≅ H') : inl ≫ (unionIso α β).hom = α.hom ≫ inl :=
  rfl

@[reassoc (attr := simp)]
theorem inr_unionIso_hom (α : G ≅ G') (β : H ≅ H') : inr ≫ (unionIso α β).hom = β.hom ≫ inr :=
  rfl

/-- The disjoint union is associative. -/
def unionAssoc (G H X : Hypergraph T) : union (union G H) X ≅ union G (union H X) where
  hom := desc (desc inl (inl ≫ inr)) (inr ≫ inr)
  inv := desc (inl ≫ inl) (desc (inr ≫ inl) inr)
  hom_inv_id := union_hom_ext (union_hom_ext (by simp) (by simp)) (by simp)
  inv_hom_id := union_hom_ext (by simp) (union_hom_ext (by simp) (by simp))

@[reassoc (attr := simp)]
theorem inl_inl_unionAssoc_hom (G H X : Hypergraph T) :
    inl ≫ inl ≫ (unionAssoc G H X).hom = inl := rfl

@[reassoc (attr := simp)]
theorem inr_inl_unionAssoc_hom (G H X : Hypergraph T) :
    inr ≫ inl ≫ (unionAssoc G H X).hom = inl ≫ inr := rfl

@[reassoc (attr := simp)]
theorem inr_unionAssoc_hom (G H X : Hypergraph T) :
    inr ≫ (unionAssoc G H X).hom = inr ≫ inr := rfl

/-- The disjoint union is commutative. -/
def unionComm (G H : Hypergraph T) : union G H ≅ union H G where
  hom := desc inr inl
  inv := desc inr inl
  hom_inv_id := union_hom_ext (by simp) (by simp)
  inv_hom_id := union_hom_ext (by simp) (by simp)

@[reassoc (attr := simp)]
theorem inl_unionComm_hom (G H : Hypergraph T) : inl ≫ (unionComm G H).hom = inr := rfl

@[reassoc (attr := simp)]
theorem inr_unionComm_hom (G H : Hypergraph T) : inr ≫ (unionComm G H).hom = inl := rfl

/-- The empty hypergraph is a left unit of the disjoint union. -/
def emptyUnion (G : Hypergraph T) : union empty G ≅ G where
  hom := desc (fromEmpty G) (𝟙 G)
  inv := inr
  hom_inv_id := union_hom_ext (Subsingleton.elim _ _) (by simp)
  inv_hom_id := by simp

/-- The empty hypergraph is a right unit of the disjoint union. -/
def unionEmpty (G : Hypergraph T) : union G empty ≅ G where
  hom := desc (𝟙 G) (fromEmpty G)
  inv := inl
  hom_inv_id := union_hom_ext (by simp) (Subsingleton.elim _ _)
  inv_hom_id := by simp

variable {f : K ⟶ G} {g : K ⟶ H} {f' : K ⟶ G'} {g' : K ⟶ H'}

/-- The morphism of pushouts induced by morphisms of spans. -/
def pushoutMap (α : G ⟶ G') (β : H ⟶ H') (hα : f ≫ α = f') (hβ : g ≫ β = g') :
    pushout f g ⟶ pushout f' g' :=
  pushoutDesc f g (α ≫ pushoutInl f' g') (β ≫ pushoutInr f' g')
    (by rw [← Category.assoc, hα, ← Category.assoc, hβ, pushout_condition])

@[reassoc (attr := simp)]
theorem inl_pushoutMap (α : G ⟶ G') (β : H ⟶ H') (hα : f ≫ α = f') (hβ : g ≫ β = g') :
    pushoutInl f g ≫ pushoutMap α β hα hβ = α ≫ pushoutInl f' g' := rfl

@[reassoc (attr := simp)]
theorem inr_pushoutMap (α : G ⟶ G') (β : H ⟶ H') (hα : f ≫ α = f') (hβ : g ≫ β = g') :
    pushoutInr f g ≫ pushoutMap α β hα hβ = β ≫ pushoutInr f' g' := rfl

/-- Isomorphic spans have isomorphic pushouts. -/
def pushoutIso (α : G ≅ G') (β : H ≅ H') (hα : f ≫ α.hom = f') (hβ : g ≫ β.hom = g') :
    pushout f g ≅ pushout f' g' where
  hom := pushoutMap α.hom β.hom hα hβ
  inv := pushoutMap α.inv β.inv (by rw [← hα, Category.assoc, α.hom_inv_id, Category.comp_id])
    (by rw [← hβ, Category.assoc, β.hom_inv_id, Category.comp_id])
  hom_inv_id := pushout_hom_ext _ _ (by simp) (by simp)
  inv_hom_id := pushout_hom_ext _ _ (by simp) (by simp)

@[simp]
theorem pushoutIso_hom (α : G ≅ G') (β : H ≅ H') (hα : f ≫ α.hom = f') (hβ : g ≫ β.hom = g') :
    (pushoutIso α β hα hβ).hom = pushoutMap α.hom β.hom hα hβ := rfl

/-- The pushout of an isomorphism `f` along `g` is the codomain of `g`. -/
noncomputable def pushoutInrIso (f : K ⟶ G) [IsIso f] (g : K ⟶ H) : H ≅ pushout f g where
  hom := pushoutInr f g
  inv := pushoutDesc f g (inv f ≫ g) (𝟙 H) (by simp)
  hom_inv_id := by simp
  inv_hom_id := pushout_hom_ext _ _
    (by simp only [Category.comp_id, inl_pushoutDesc_assoc, Category.assoc]
        rw [← pushout_condition, IsIso.inv_hom_id_assoc])
    (by simp)

@[reassoc (attr := simp)]
theorem inl_pushoutInrIso_inv (f : K ⟶ G) [IsIso f] (g : K ⟶ H) :
    pushoutInl f g ≫ (pushoutInrIso f g).inv = inv f ≫ g := rfl

@[reassoc (attr := simp)]
theorem inr_pushoutInrIso_inv (f : K ⟶ G) [IsIso f] (g : K ⟶ H) :
    pushoutInr f g ≫ (pushoutInrIso f g).inv = 𝟙 H := rfl

/-- The pushout of `f` along an isomorphism `g` is the codomain of `f`. -/
noncomputable def pushoutInlIso (f : K ⟶ G) (g : K ⟶ H) [IsIso g] : G ≅ pushout f g where
  hom := pushoutInl f g
  inv := pushoutDesc f g (𝟙 G) (inv g ≫ f) (by simp)
  hom_inv_id := by simp
  inv_hom_id := pushout_hom_ext _ _
    (by simp)
    (by simp only [Category.comp_id, inr_pushoutDesc_assoc, Category.assoc]
        rw [pushout_condition, IsIso.inv_hom_id_assoc])

@[reassoc (attr := simp)]
theorem inl_pushoutInlIso_inv (f : K ⟶ G) (g : K ⟶ H) [IsIso g] :
    pushoutInl f g ≫ (pushoutInlIso f g).inv = 𝟙 G := rfl

@[reassoc (attr := simp)]
theorem inr_pushoutInlIso_inv (f : K ⟶ G) (g : K ⟶ H) [IsIso g] :
    pushoutInr f g ≫ (pushoutInlIso f g).inv = inv g ≫ f := rfl

end functoriality

end Hypergraph

end Dataflow
