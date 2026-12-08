import Mathlib.MeasureTheory.Measure.DiracProba
import Relational.ReactiveTS
import Stochastic.Basic

/-!
  A reactive transition system (`ReactiveTS`) may be interpreted as a
  reactive MDP whose transition kernels are all Dirac measures, which is the
  output of `ReactiveTS.toMDP`. Given the current state and external inputs,
  the original reactive TS defines a unique successor state; the induced
  reactive MDP is one that places a Dirac point mass at this unique
  successor state.
-/

open MeasureTheory

universe u

variable {Extl State : Type u} [MeasurableSpace State]

namespace ReactiveTS

/-- The reactive MDP of a reactive transition system: each distribution is
    the Dirac probability measure on the unique state that `init` or `update`
    computes, and the preconditions on the inputs are the same. -/
noncomputable def toMDP (M : ReactiveTS Extl State) : ReactiveMDP Extl State where
  init l     := diracProba (M.init l)
  update x l := diracProba (M.update x l)
  init_pre   := M.init_pre
  update_pre := M.update_pre

end ReactiveTS
