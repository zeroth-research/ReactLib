import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
  Markov decision processes (MDPs). An action is a valuation of the external
  variables. In each state, an action induces a distribution of the next
  state.

  Reactive transition systems with deterministic atoms embed into MDPs.
  Take a reactive transition system with inputs (`Relational.ReactiveTS`)
  whose atoms are deterministic. It can be read as an MDP whose probability
  kernels are all Dirac. Fix a sequence of values of the external
  variables. The transition system then has exactly one run on
  it, and the MDP puts all of its mass on that run.
-/
