/-
Open hypergraphs over a theory: hypergraphs with an input and an output interface.

An open hypergraph `a → b` is a cospan `discrete a → G ← discrete b` of hypergraphs: a
hypergraph `G` with a list of input vertices, one of each sort of `a`, and a list of output
vertices, one of each sort of `b`. The lists are arbitrary: a vertex may appear several times
in them, or in both, or in neither. Open hypergraphs are the string diagrams of the theory:
composition glues the outputs of one to the inputs of the next (a pushout), and the tensor
product puts two side by side (a disjoint union).
-/
import Mathlib.Data.List.FinRange
import Dataflow.Hypergraph.Colimits

namespace Dataflow

open CategoryTheory

universe u

variable {S : Type} {Op : Type u} {T : Theory S Op}

/-- An open hypergraph from `a` to `b` over the theory `T`. -/
structure OpenHypergraph (T : Theory S Op) (a b : Mono S) where
  /-- The underlying hypergraph. -/
  graph : Hypergraph T
  /-- The input interface: one vertex for each sort of `a`. -/
  inputs : List graph.V
  /-- The output interface: one vertex for each sort of `b`. -/
  outputs : List graph.V
  inputs_typed : inputs.map graph.vlabel = a
  outputs_typed : outputs.map graph.vlabel = b

namespace Hypergraph

/-- The hypergraph with vertices `V`, labelled by `vlabel`, and no hyperedges. -/
abbrev edgeless (V : Type) [Finite V] (vlabel : V → S) : Hypergraph T where
  V := V
  E := Empty
  vlabel := vlabel
  elabel e := e.elim
  src e := e.elim
  tgt e := e.elim
  src_typed e := e.elim
  tgt_typed e := e.elim

end Hypergraph

namespace OpenHypergraph

variable {a b c a' b' : Mono S}

/-! ### Interfaces as legs of a cospan -/

theorem length_inputs (F : OpenHypergraph T a b) : F.inputs.length = a.length := by
  simpa using congrArg List.length F.inputs_typed

theorem length_outputs (F : OpenHypergraph T a b) : F.outputs.length = b.length := by
  simpa using congrArg List.length F.outputs_typed

/-- The left leg of the cospan: the `i`-th vertex of `discrete a` goes to the `i`-th input. -/
def legL (F : OpenHypergraph T a b) : Hypergraph.discrete a ⟶ F.graph where
  fV i := F.inputs[i.val]'(by rw [F.length_inputs]; exact i.isLt)
  fE e := e.elim
  vlabel_fV i := by
    have h := List.getElem_of_eq F.inputs_typed (i := i.val) (by simp [F.length_inputs])
    rw [List.getElem_map] at h
    exact h
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

/-- The right leg of the cospan: the `i`-th vertex of `discrete b` goes to the `i`-th output. -/
def legR (F : OpenHypergraph T a b) : Hypergraph.discrete b ⟶ F.graph where
  fV i := F.outputs[i.val]'(by rw [F.length_outputs]; exact i.isLt)
  fE e := e.elim
  vlabel_fV i := by
    have h := List.getElem_of_eq F.outputs_typed (i := i.val) (by simp [F.length_outputs])
    rw [List.getElem_map] at h
    exact h
  elabel_fE e := e.elim
  src_fE e := e.elim
  tgt_fE e := e.elim

/-! ### Isomorphisms of open hypergraphs -/

/-- An isomorphism of open hypergraphs: an isomorphism of the underlying hypergraphs that maps
the inputs to the inputs and the outputs to the outputs, position by position. -/
structure Iso (F G : OpenHypergraph T a b) where
  /-- The isomorphism of the underlying hypergraphs. -/
  iso : F.graph ≅ G.graph
  inputs_eq : F.inputs.map iso.hom.fV = G.inputs
  outputs_eq : F.outputs.map iso.hom.fV = G.outputs

namespace Iso

/-- The identity isomorphism. -/
def refl (F : OpenHypergraph T a b) : Iso F F where
  iso := CategoryTheory.Iso.refl _
  inputs_eq := by simp
  outputs_eq := by simp

/-- The inverse isomorphism. -/
def symm {F G : OpenHypergraph T a b} (e : Iso F G) : Iso G F where
  iso := e.iso.symm
  inputs_eq := by rw [← e.inputs_eq]; simp [List.map_map, Function.comp_def]
  outputs_eq := by rw [← e.outputs_eq]; simp [List.map_map, Function.comp_def]

/-- The composite isomorphism. -/
def trans {F G H : OpenHypergraph T a b} (e : Iso F G) (e' : Iso G H) : Iso F H where
  iso := e.iso ≪≫ e'.iso
  inputs_eq := by rw [← e'.inputs_eq, ← e.inputs_eq]; simp [List.map_map, Function.comp_def]
  outputs_eq := by rw [← e'.outputs_eq, ← e.outputs_eq]; simp [List.map_map, Function.comp_def]

end Iso

/-- Isomorphism, as an equivalence relation on the open hypergraphs from `a` to `b`. -/
instance isoSetoid (a b : Mono S) : Setoid (OpenHypergraph T a b) where
  r F G := Nonempty (Iso F G)
  iseqv := ⟨fun F => ⟨Iso.refl F⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩

theorem Iso.equiv {F G : OpenHypergraph T a b} (e : Iso F G) : F ≈ G := ⟨e⟩

/-! ### Changing the boundary along an equality -/

/-- The same open hypergraph, seen with equal boundaries. Monomials that are equal but not
definitionally so, such as `(a ++ b) ++ c` and `a ++ (b ++ c)`, need it to be compared. -/
abbrev cast (F : OpenHypergraph T a b) {a' b' : Mono S} (ha : a = a') (hb : b = b') :
    OpenHypergraph T a' b' where
  graph := F.graph
  inputs := F.inputs
  outputs := F.outputs
  inputs_typed := F.inputs_typed.trans ha
  outputs_typed := F.outputs_typed.trans hb

/-! ### Generators -/

/-- The open hypergraph with no hyperedges, vertices `V`, and the given interfaces. -/
abbrev ofDiscrete (V : Type) [Finite V] (vlabel : V → S) (inputs outputs : List V)
    (hin : inputs.map vlabel = a) (hout : outputs.map vlabel = b) : OpenHypergraph T a b where
  graph := Hypergraph.edgeless V vlabel
  inputs := inputs
  outputs := outputs
  inputs_typed := hin
  outputs_typed := hout

/-- The identity on `a`: one vertex of each sort of `a`, both an input and an output. -/
abbrev id (a : Mono S) : OpenHypergraph T a a :=
  ofDiscrete (Fin a.length) (a[·]) (List.finRange a.length) (List.finRange a.length)
    (by simp) (by simp)

/-- The symmetry `a ⊗ b → b ⊗ a`, which crosses the wires of `a` over those of `b`. -/
abbrev swap (a b : Mono S) : OpenHypergraph T (a ++ b) (b ++ a) :=
  ofDiscrete (Fin a.length ⊕ Fin b.length) (Sum.elim (a[·]) (b[·]))
    ((List.finRange a.length).map .inl ++ (List.finRange b.length).map .inr)
    ((List.finRange b.length).map .inr ++ (List.finRange a.length).map .inl)
    (by simp [List.map_map, Function.comp_def]) (by simp [List.map_map, Function.comp_def])

/-- Copying a wire of sort `s`. -/
def copy (s : S) : OpenHypergraph T [s] [s, s] :=
  ofDiscrete Unit (fun _ => s) [()] [(), ()] rfl rfl

/-- Discarding a wire of sort `s`. -/
def discard (s : S) : OpenHypergraph T [s] [] :=
  ofDiscrete Unit (fun _ => s) [()] [] rfl rfl

/-- Merging two wires of sort `s`. -/
def merge (s : S) : OpenHypergraph T [s, s] [s] :=
  ofDiscrete Unit (fun _ => s) [(), ()] [()] rfl rfl

/-- Creating a wire of sort `s`. -/
def unit (s : S) : OpenHypergraph T [] [s] :=
  ofDiscrete Unit (fun _ => s) [] [()] rfl rfl

/-- The hypergraph of one operation: a vertex for each input and each output, and a hyperedge
from the inputs to the outputs. -/
def boxGraph (o : Op) : Hypergraph T where
  V := Fin (T.dom o).length ⊕ Fin (T.cod o).length
  E := Unit
  vlabel := Sum.elim ((T.dom o)[·]) ((T.cod o)[·])
  elabel _ := o
  src _ := (List.finRange _).map .inl
  tgt _ := (List.finRange _).map .inr
  src_typed _ := by simp [List.map_map, Function.comp_def]
  tgt_typed _ := by simp [List.map_map, Function.comp_def]

/-- The open hypergraph of one operation `o : dom o → cod o`. -/
def box (o : Op) : OpenHypergraph T (T.dom o) (T.cod o) where
  graph := boxGraph o
  inputs := (boxGraph o).src ()
  outputs := (boxGraph o).tgt ()
  inputs_typed := (boxGraph o).src_typed ()
  outputs_typed := (boxGraph o).tgt_typed ()

/-! ### Composition and tensor product -/

/-- The sequential composite of `F : a → b` and `G : b → c`: the pushout of the outputs of `F`
and the inputs of `G`, which glues the `i`-th output of `F` to the `i`-th input of `G`. -/
abbrev compose (F : OpenHypergraph T a b) (G : OpenHypergraph T b c) : OpenHypergraph T a c where
  graph := Hypergraph.pushout F.legR G.legL
  inputs := F.inputs.map (Hypergraph.pushoutInl F.legR G.legL).fV
  outputs := G.outputs.map (Hypergraph.pushoutInr F.legR G.legL).fV
  inputs_typed := by rw [Hypergraph.map_fV_vlabel, F.inputs_typed]
  outputs_typed := by rw [Hypergraph.map_fV_vlabel, G.outputs_typed]

/-- The tensor product of `F : a → b` and `G : a' → b'`: their disjoint union, with the
interfaces of `F` before those of `G`. -/
abbrev tensor (F : OpenHypergraph T a b) (G : OpenHypergraph T a' b') :
    OpenHypergraph T (a ++ a') (b ++ b') where
  graph := Hypergraph.union F.graph G.graph
  inputs := F.inputs.map (Hypergraph.inl).fV ++ G.inputs.map (Hypergraph.inr).fV
  outputs := F.outputs.map (Hypergraph.inl).fV ++ G.outputs.map (Hypergraph.inr).fV
  inputs_typed := by
    rw [List.map_append, Hypergraph.map_fV_vlabel, Hypergraph.map_fV_vlabel, F.inputs_typed,
      G.inputs_typed]
  outputs_typed := by
    rw [List.map_append, Hypergraph.map_fV_vlabel, Hypergraph.map_fV_vlabel, F.outputs_typed,
      G.outputs_typed]

end OpenHypergraph

end Dataflow
