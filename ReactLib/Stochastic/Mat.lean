-- Imports Mathlib's σ-algebra on `Matrix m n α`. Given a σ-algebra on the
-- entry type `α`, the σ-algebra on `Matrix m n α` is the least one in which
-- every coordinate projection `M ↦ M i j` is measurable.
import Mathlib.Analysis.Matrix.MeasurableSpace

-- Below we declare σ-algebras on types for which no default σ-algebra is
-- provided by Mathlib (or elsewhere).

/-- The discrete σ-algebra on bit vectors, as Mathlib's on `Fin n`.
    TODO: upstream into Mathlib and remove from here. -/
instance BitVec.instMeasurableSpace (w : ℕ) : MeasurableSpace (BitVec w) := ⊤
