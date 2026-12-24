/-
Monomials and polynomials: the product types and sums of product types built from sorts.
-/
import Mathlib.Data.List.Basic

namespace Dataflow

universe u

/-- A monomial over sorts `A`: the product type `a₁ ⊗ … ⊗ aₙ`, as the word of its sorts. The
empty word is the unit type `I`, and `⊗` is concatenation `++`.

It is an abbreviation for `List A`, so that every lemma about lists applies. -/
abbrev Mono (A : Type u) := List A

/-- A polynomial over sorts `A`: the sum type `m₁ ⊕ … ⊕ mₖ` of monomials, as the list of its
summands. The empty list is the empty type `0`. -/
abbrev Poly (A : Type u) := List (Mono A)

end Dataflow
