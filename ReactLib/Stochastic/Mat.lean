-- Imports Mathlib's σ-algebra on `Matrix m n α`. Given a σ-algebra on the
-- entry type `α`, the σ-algebra on `Matrix m n α` is the least one in which
-- every coordinate projection `M ↦ M i j` is measurable.
import Mathlib.Analysis.Matrix.MeasurableSpace

/-- Singletons of matrices are measurable when singletons of their entries
    are. Mathlib proves this for `m → n → α`, which `Matrix m n α` is by
    definition, but instance search does not unfold the `def` `Matrix`.
    To be potentially upstreamed into Mathlib. -/
instance Matrix.instMeasurableSingletonClass {m n α : Type*} [Countable m] [Countable n]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    MeasurableSingletonClass (Matrix m n α) :=
  inferInstanceAs (MeasurableSingletonClass (m → n → α))

-- Below we declare σ-algebras on types for which no default σ-algebra is
-- provided by Mathlib (or elsewhere).

/-- The discrete σ-algebra on bit vectors, as Mathlib's on `Fin n`.
    TODO: upstream into Mathlib and remove from here. -/
instance BitVec.instMeasurableSpace (w : ℕ) : MeasurableSpace (BitVec w) := ⊤
