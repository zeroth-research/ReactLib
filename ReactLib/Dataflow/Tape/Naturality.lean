/-
Merging and creating tapes is natural with respect to every tape diagram, up to the equations.

Every tape diagram is built from tape diagrams of functions and boxes by composition and sums
(`Tape.hom_induction'`, from the decomposition of right-monogamous acyclic open hypergraphs), and
the equations make merging and creating tapes natural with respect to boxes.
-/
import Dataflow.Tape.Discrete

namespace Dataflow

open CategoryTheory MonoidalCategory Poly

universe u

variable {S : Type} {Op : Type u}

namespace Tape

variable {T : Theory S Op} {bool : S}

open OpenHypergraph

/-- The object of a polynomial, in tapes over `T` with Boolean sort `bool`. -/
local notation "ob" => of (T := T) (bool := bool)

/-- **Induction on tape diagrams.** A property of tape diagrams that holds for the tape diagrams
of functions and of boxes, and is closed under composition and sums, holds for all of them. -/
theorem hom_induction' {Q : ∀ {A B : Poly S}, (ob A ⟶ ob B) → Prop}
    (hofFn : ∀ {A B : Poly S} (f : Fin A.length → Fin B.length) (hf : ∀ i, B[f i] = A[i]),
      Q (ofFn f hf))
    (hbox : ∀ o : TapeOp T,
      Q (homOf (box (T := tapeTheory T bool) o) (monogamous_box _).2 (acyclic_box _)))
    (hcomp : ∀ {A B C : Poly S} (f : ob A ⟶ ob B) (g : ob B ⟶ ob C), Q f → Q g → Q (f ≫ g))
    (hsum : ∀ {A B A' B' : Poly S} (f : ob A ⟶ ob B) (g : ob A' ⟶ ob B'), Q f → Q g →
      Q (sum f g))
    {A B : Poly S} (f : ob A ⟶ ob B) : Q f := by
  obtain ⟨f, hf⟩ := f
  induction f using Boundary.hom_induction with | h F => ?_
  have hofFn' : ∀ {a b : Poly S} {G : OpenHypergraph (tapeTheory T bool) a b}
      (f : Fin a.length → Fin b.length) (hf : ∀ i, b[f i] = a[i]),
      G ≈ OpenHypergraph.ofFn f hf → ∀ h h', Q (homOf G h h') := fun f hf e h h' => by
    rw [show homOf _ h h' = ofFn f hf from hom_injective (Quotient.sound e)]
    exact hofFn f hf
  refine rightMonogamous_acyclic_induction
    (P := fun {a b} F => ∀ h h', Q (homOf (T := T) (bool := bool) (A := a) (B := b) F h h'))
    { equiv := fun {a b F G} e hP h h' => by
        have := hP ((rightMonogamous_iff_of_equiv e).2 h) ((acyclic_iff_of_equiv e).2 h')
        rwa [show homOf F _ _ = homOf G h h' from hom_injective (Quotient.sound e)] at this
      id := fun a => hofFn' _ _ (id_equiv_ofFn a)
      swap := fun s t => hofFn' _ _ (swap_equiv_ofFn s t)
      merge := fun s => hofFn' _ _ (merge_equiv_ofFn s)
      unit := fun s => hofFn' _ _ (unit_equiv_ofFn s)
      box := fun o _ _ => hbox o
      compose := fun hF hF' hG hG' ihF ihG _ _ => hcomp _ _ (ihF hF hF') (ihG hG hG')
      tensor := fun hF hF' hG hG' ihF ihG _ _ => hsum _ _ (ihF hF hF') (ihG hG hG') }
    F hf.1 hf.2 hf.1 hf.2

variable {A B A' B' : Poly S}

/-- Merging tapes is natural. -/
theorem mergeP_natural (f : ob A ⟶ ob B) :
    TapeEq (sum f f ≫ mergeP B) (mergeP A ≫ f) := by
  induction f using hom_induction' with
  | hofFn f hf => exact .of_eq (sum_ofFn_comp_mergeP hf) (rfl) (.refl _)
  | hbox o =>
    cases o with
    | branch X Y => exact .ax (.merge_branch X Y)
    | diagram h => exact .ax (.merge_diagram h)
  | hcomp f g ihf ihg =>
    refine .of_eq (by rw [← sum_comp_sum, Category.assoc]) (Category.assoc _ _ _).symm
      ((TapeEq.refl _).comp ihg |>.trans ?_)
    exact .of_eq (Category.assoc _ _ _).symm rfl (ihf.comp (.refl g))
  | hsum f g ihf ihg =>
    refine .of_eq (by rw [mergeP_append, ← Category.assoc, sum_sum_comp_interchange,
      Category.assoc, sum_comp_sum]) (by rw [mergeP_append, Category.assoc, sum_comp_sum])
      ((TapeEq.refl _).comp (ihf.sum ihg))

/-- Creating tapes is natural. -/
theorem zeroP_natural (f : ob A ⟶ ob B) : TapeEq (zeroP A ≫ f) (zeroP B) := by
  induction f using hom_induction' with
  | hofFn f hf => exact .of_eq (zeroP_comp_ofFn hf) rfl (.refl _)
  | hbox o =>
    cases o with
    | branch X Y => exact .ax (.zero_branch X Y)
    | diagram h => exact .ax (.zero_diagram h)
  | hcomp f g ihf ihg =>
    exact .trans (.of_eq (Category.assoc _ _ _).symm rfl (ihf.comp (.refl g))) ihg
  | @hsum A B A' B' f g ihf ihg =>
    have h : ∀ C C' : Poly S,
        zeroP (T := T) (bool := bool) (C ++ C') = sum (zeroP C) (zeroP C') := fun C C' => by
      simp only [zeroP, sum_ofFn]
      exact ofFn_congr _ _ fun i => i.elim0
    exact .of_eq (by rw [h, sum_comp_sum]) (h B B') (ihf.sum ihg)

end Tape

end Dataflow
