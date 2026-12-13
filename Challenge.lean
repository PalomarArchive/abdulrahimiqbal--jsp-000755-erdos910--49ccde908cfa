module

public import Mathlib

/-!
# Erdős Problem 910 — M. E. Rudin (1958) Theorem under CH (`JSP-000755`)

Formalization of Mary Ellen Rudin's 1958 theorem (*Fund. Math.* 46, 15–24), disproving under the
Continuum Hypothesis Erdős's 1944 conjecture (*Bull. Amer. Math. Soc.* 50, p. 443) that every
connected set $C$ contains a nontrivial connected subset $C'$ with $|C \setminus C'| = \mathfrak{c}$.

The exact statement of `Erdos910.erdos_910.variants.rudin_CH` matches
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures),
`FormalConjectures/ErdosProblems/910.lean`.

We also include:
- `Erdos910.erdos_910_rudin_card_connected`: Rudin's set $M$ has at most $\mathfrak{c}$ nontrivial
  connected subsets.
- `Erdos910.erdos_910_dim1_positive`: The ZFC positive resolution of `erdos_910.parts.i` in
  dimension $n = 1$.

*References:*
- [Er44] Erdős, P., *Some remarks on connected sets*. Bull. Amer. Math. Soc. 50 (1944), 442–446.
- [Er82e] Erdős, P., *Some of my favourite problems which recently have been solved*. (1982), 59–79.
- [Ru58] Rudin, M. E., *A connected subset of the plane*. Fund. Math. 46 (1958), 15–24.
-/

@[expose] public section

open scoped Cardinal

namespace Erdos910

/--
Assume the continuum hypothesis. Rudin [Ru58, p. 15] constructed a connected subset $M$ of the
plane, with more than one point, such that $M\setminus N$ is at most countable for every connected
subset $N\subseteq M$ with more than one point.
-/
theorem erdos_910.variants.rudin_CH :
    (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  sorry

/--
Cardinality corollary of Rudin's theorem [Ru58]: under CH, there exists a nontrivial connected
subset $M \subseteq \mathbb{R}^2$ having at most $\mathfrak{c}$ nontrivial connected subsets.
-/
theorem erdos_910_rudin_card_connected :
    (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
      Cardinal.mk {N : Set (EuclideanSpace ℝ (Fin 2)) |
        N ⊆ M ∧ IsConnected N ∧ N.Nontrivial} ≤ 𝔠 := by
  sorry

/--
Dimension $n = 1$ positive case of `erdos_910.parts.i` (in ZFC): every nontrivial connected subset
$X \subseteq \mathbb{R}^1$ contains a nontrivial connected subset $Y \subseteq X$ not homeomorphic
to $X$.
-/
theorem erdos_910_dim1_positive :
    ∀ (X : Set (EuclideanSpace ℝ (Fin 1))), IsConnected X → X.Nontrivial →
      ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  sorry

end Erdos910
