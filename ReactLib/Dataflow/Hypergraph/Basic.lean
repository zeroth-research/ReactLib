/-
Hypergraphs over a theory, and their morphisms.

Following Bonchi, Gadducci, Kissinger, Sobociński and Zanasi (*String diagram rewrite theory I*),
a hypergraph over a theory `T` has vertices labelled by sorts and hyperedges labelled by
operations. A hyperedge has an ordered list of sources and an ordered list of targets, whose
sorts are the domain and the codomain of its operation: it is a box of the string diagram, and
the vertices are its wires.
-/
import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Iso
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Basic.Finite.Sum
import Dataflow.Theory

namespace Dataflow

open CategoryTheory

universe u

variable {S : Type} {Op : Type u}

/-- A finite hypergraph over the theory `T`. Vertices carry sorts and hyperedges operations, and
every hyperedge is well typed: the sorts of its sources are the domain of its operation, and
those of its targets its codomain. -/
structure Hypergraph (T : Theory S Op) where
  /-- The vertices: the wires. -/
  V : Type
  /-- The hyperedges: the boxes. -/
  E : Type
  [finV : Finite V]
  [finE : Finite E]
  /-- The sort of each vertex. -/
  vlabel : V → S
  /-- The operation of each hyperedge. -/
  elabel : E → Op
  /-- The sources of each hyperedge, in order. -/
  src : E → List V
  /-- The targets of each hyperedge, in order. -/
  tgt : E → List V
  src_typed : ∀ e, (src e).map vlabel = T.dom (elabel e)
  tgt_typed : ∀ e, (tgt e).map vlabel = T.cod (elabel e)

attribute [instance] Hypergraph.finV Hypergraph.finE

namespace Hypergraph

variable {T : Theory S Op}

/-- A morphism of hypergraphs: maps of vertices and of hyperedges that preserve labels, sources
and targets. -/
structure Hom (G H : Hypergraph T) where
  /-- The image of each vertex. -/
  fV : G.V → H.V
  /-- The image of each hyperedge. -/
  fE : G.E → H.E
  vlabel_fV : ∀ v, H.vlabel (fV v) = G.vlabel v
  elabel_fE : ∀ e, H.elabel (fE e) = G.elabel e
  src_fE : ∀ e, H.src (fE e) = (G.src e).map fV
  tgt_fE : ∀ e, H.tgt (fE e) = (G.tgt e).map fV

attribute [simp] Hom.vlabel_fV Hom.elabel_fE Hom.src_fE Hom.tgt_fE

namespace Hom

@[ext]
theorem ext' {G H : Hypergraph T} {f g : Hom G H} (hV : f.fV = g.fV) (hE : f.fE = g.fE) :
    f = g := by
  cases f; cases g; cases hV; cases hE; rfl

/-- The identity morphism. -/
@[simps]
def id (G : Hypergraph T) : Hom G G where
  fV := fun v => v
  fE := fun e => e
  vlabel_fV _ := rfl
  elabel_fE _ := rfl
  src_fE _ := by simp
  tgt_fE _ := by simp

/-- The composite of two morphisms, first `f` then `g`. -/
@[simps]
def comp {G H K : Hypergraph T} (f : Hom G H) (g : Hom H K) : Hom G K where
  fV := g.fV ∘ f.fV
  fE := g.fE ∘ f.fE
  vlabel_fV _ := by simp
  elabel_fE _ := by simp
  src_fE _ := by simp
  tgt_fE _ := by simp

end Hom

/-- Hypergraphs over `T` and their morphisms form a category. -/
instance : Category.{0} (Hypergraph T) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

@[ext]
theorem hom_ext {G H : Hypergraph T} {f g : G ⟶ H} (hV : ∀ v, f.fV v = g.fV v)
    (hE : ∀ e, f.fE e = g.fE e) : f = g :=
  Hom.ext' (funext hV) (funext hE)

@[simp] theorem id_fV (G : Hypergraph T) (v : G.V) : (𝟙 G : G ⟶ G).fV v = v := rfl
@[simp] theorem id_fE (G : Hypergraph T) (e : G.E) : (𝟙 G : G ⟶ G).fE e = e := rfl
@[simp] theorem comp_fV {G H K : Hypergraph T} (f : G ⟶ H) (g : H ⟶ K) (v : G.V) :
    (f ≫ g).fV v = g.fV (f.fV v) := rfl
@[simp] theorem comp_fE {G H K : Hypergraph T} (f : G ⟶ H) (g : H ⟶ K) (e : G.E) :
    (f ≫ g).fE e = g.fE (f.fE e) := rfl

@[simp] theorem id_fV' (G : Hypergraph T) : (𝟙 G : G ⟶ G).fV = fun v => v := rfl
@[simp] theorem id_fE' (G : Hypergraph T) : (𝟙 G : G ⟶ G).fE = fun e => e := rfl
@[simp] theorem comp_fV' {G H K : Hypergraph T} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).fV = g.fV ∘ f.fV := rfl
@[simp] theorem comp_fE' {G H K : Hypergraph T} (f : G ⟶ H) (g : H ⟶ K) :
    (f ≫ g).fE = g.fE ∘ f.fE := rfl

/-- Mapping a list of vertices along a morphism keeps its sorts. -/
@[simp]
theorem map_fV_vlabel {G H : Hypergraph T} (f : G ⟶ H) (l : List G.V) :
    (l.map f.fV).map H.vlabel = l.map G.vlabel := by
  simp [List.map_map, Function.comp_def]

/-- The vertices of an isomorphism's inverse undo those of the isomorphism. -/
@[simp]
theorem inv_fV_hom_fV {G H : Hypergraph T} (e : G ≅ H) (v : G.V) :
    e.inv.fV (e.hom.fV v) = v := by
  rw [← comp_fV, e.hom_inv_id, id_fV]

@[simp]
theorem hom_fV_inv_fV {G H : Hypergraph T} (e : G ≅ H) (v : H.V) :
    e.hom.fV (e.inv.fV v) = v := by
  rw [← comp_fV, e.inv_hom_id, id_fV]

/-- A morphism that is bijective on vertices and on hyperedges is an isomorphism. -/
theorem isIso_of_bijective {G H : Hypergraph T} (f : G ⟶ H) (hV : Function.Bijective f.fV)
    (hE : Function.Bijective f.fE) : IsIso f := by
  let eV := Equiv.ofBijective _ hV
  let eE := Equiv.ofBijective _ hE
  have hmap : Function.Injective (List.map f.fV) := List.map_injective_iff.2 hV.1
  have hV' : ∀ v, f.fV (eV.symm v) = v := eV.apply_symm_apply
  have hE' : ∀ e, f.fE (eE.symm e) = e := eE.apply_symm_apply
  let g : H ⟶ G :=
    { fV := eV.symm
      fE := eE.symm
      vlabel_fV := fun v => by rw [← f.vlabel_fV, hV']
      elabel_fE := fun e => by rw [← f.elabel_fE, hE']
      src_fE := fun e => hmap (by
        rw [← f.src_fE, hE', List.map_map]
        simp [Function.comp_def, hV'])
      tgt_fE := fun e => hmap (by
        rw [← f.tgt_fE, hE', List.map_map]
        simp [Function.comp_def, hV']) }
  exact ⟨⟨g, hom_ext (fun v => eV.symm_apply_apply v) (fun e => eE.symm_apply_apply e),
    hom_ext hV' hE'⟩⟩

/-- The discrete hypergraph of a monomial `a`: one vertex of each sort of `a`, in order, and no
hyperedges. These are the interfaces of open hypergraphs. -/
abbrev discrete (a : Mono S) : Hypergraph T where
  V := Fin a.length
  E := Empty
  vlabel i := a[i]
  elabel e := e.elim
  src e := e.elim
  tgt e := e.elim
  src_typed e := e.elim
  tgt_typed e := e.elim

@[simp] theorem discrete_vlabel (a : Mono S) (i : Fin a.length) :
    (discrete (T := T) a).vlabel i = a[i] := rfl

end Hypergraph

end Dataflow
