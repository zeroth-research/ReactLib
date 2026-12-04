import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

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

open MeasureTheory

universe u v

/-- A Markov decision process (MDP). Its actions are the values of the
    external variables, `Extl`: given them, `init` gives a distribution of the
    initial state, and `update` a distribution of the next state from the
    current one. Both are `ProbabilityMeasure`s, so their total mass is 1 by
    their type; as a `Measure`, each has an `IsProbabilityMeasure` instance. -/
structure ReactiveMDP (Extl: Type u) (State: Type v) [MeasurableSpace State] where
  /-- distribution of the initial state, given the inputs -/
  init   : Extl → ProbabilityMeasure State
  /-- distribution of the next state, given the state and the inputs -/
  update : State → Extl → ProbabilityMeasure State
  /-- allowed initial inputs -/
  init_pre: Extl → Prop
  /-- allowed inputs at each step (the enabled actions) -/
  update_pre: Extl → Prop
