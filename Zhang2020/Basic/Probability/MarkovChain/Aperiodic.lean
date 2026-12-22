module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

/-! # Aperiodic matrices

The transition matrix of a Markov chain on a finite set is aperiodic when, at every state, the
return times have greatest common divisor `1`. The convergence theorem for finite chains, for an
irreducible aperiodic transition matrix, is `External.Feller1968.tendsto_pow_apply`. -/

@[expose] public section

namespace Matrix

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- A nonnegative square matrix is aperiodic when, at every index, the lengths of the closed paths
of positive entries have greatest common divisor `1`: every `d` that divides each `k > 0` with
`(P ^ k) i i > 0` is `1`. -/
def IsAperiodic (P : Matrix S S ℝ) : Prop :=
  ∀ i, ∀ d : ℕ, (∀ k, 0 < k → 0 < (P ^ k) i i → d ∣ k) → d = 1

end Matrix
