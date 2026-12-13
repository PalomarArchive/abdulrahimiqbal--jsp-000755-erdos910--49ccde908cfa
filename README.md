# Erdős Problem #910 — M. E. Rudin (1958) Theorem in Lean 4 (`JSP-000755`)

A complete, self-contained, sorry-free Lean `v4.36.0` + Mathlib formalization of Mary Ellen Rudin's 1958 theorem (*Fund. Math.* 46, 15–24), disproving under the Continuum Hypothesis Erdős's 1944 conjecture (*Bull. Amer. Math. Soc.* 50, p. 443) that every connected subset $C$ of the plane contains a nontrivial connected subset $C'$ with $|C \setminus C'| = \mathfrak{c}$.

## Main Theorems

All declarations live in `namespace Erdos910` (exported via `Erdos910` and `Solution`):

1. **`Erdos910.erdos_910.variants.rudin_CH`** (matching `google-deepmind/formal-conjectures`, `FormalConjectures/ErdosProblems/910.lean` verbatim):
   ```lean
   theorem erdos_910.variants.rudin_CH :
       (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
         ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable
   ```
2. **`Erdos910.erdos_910_rudin_card_connected`**:
   ```lean
   theorem erdos_910_rudin_card_connected :
       (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
         Cardinal.mk {N : Set (EuclideanSpace ℝ (Fin 2)) |
           N ⊆ M ∧ IsConnected N ∧ N.Nontrivial} ≤ 𝔠
   ```
3. **`Erdos910.erdos_910_dim1_positive`** (ZFC positive resolution of `erdos_910.parts.i` in dimension $n = 1$):
   ```lean
   theorem erdos_910_dim1_positive :
       ∀ (X : Set (EuclideanSpace ℝ (Fin 1))), IsConnected X → X.Nontrivial →
         ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X)
   ```

## Proof Architecture (~9,400 LOC)

The construction works entirely inside an explicit piecewise-linear tent Knaster buckethandle continuum `BH ⊆ ℝ²` (completely avoiding the Jordan Curve Theorem):

- **`Erdos910/Cantor.lean` (975 LOC):** Middle-thirds Cantor set `C ⊆ [0, 1/3]`, Cantor space `CantorSeq = ℕ → Bool`, cylinder sets `Cyl w`, bit-flip shift `psi : CantorSeq → CantorSeq`, affine angle map `iterAngle`, and cylinder-word combinatorics.
- **`Erdos910/Buckethandle.lean` (2,479 LOC):** Explicit tent Knaster buckethandle `BH ⊆ EuclideanSpace ℝ (Fin 2)`, global shift homeomorphism `Phi : BH ≃ₜ BH`, compactness and connectedness of `BH`, the Master Structure Theorem (`proper_subcontinuum_subset_upperStrand`), indecomposability (`BH_indecomposable`), composants (`composant`), and countability of strands meeting a composant.
- **`Erdos910/Sections.lean` (2,616 LOC):** Sections `Sec`, strips `Sec.strip`, blocks `Sec.block`, boxes `Sec.box`, left/right open separations `sideLeft`/`sideRight`, separating sets `IsSeparating`, Rudin's family `G(S)` (`InG`), collar/localization lemmas, strip decomposition (`strip_decomp_14d`), and finite box intersection (`sec_inter_finite_boxes`).
- **`Erdos910/RudinLemmas.lean` (2,020 LOC):** Full proofs of Rudin's Lemmas 1, 2, 4 (regular-open refinement `D₁ = interior (closure D)`), and 3 (nested cylinder-box construction of separating set `T` avoiding `A` and `G(S)`-avoidable for all `S` disjoint from `B`).
- **`Erdos910/Main.lean` (1,293 LOC):** Cardinality bounds on `BH`, `GoodB`, `GoodS`; Case 2(ii)(b) `G(S)`-avoidability sublemma; `Ordinal.limitRecOn` transfinite recursion of length `ω₁` preserving Rudin's invariants H1–H5; metric `infDist` connectedness proof and condensation-point proof of countable complement; proofs of all three main theorems.

## Verification

- **Toolchain:** `leanprover/lean4:v4.36.0` with Mathlib `v4.36.0` (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`)
- **Axioms:** Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`), zero `sorry`, zero `admit`, zero `native_decide`, zero custom axioms.

```bash
lake exe cache get
lake build Erdos910 Challenge Solution
lake env lean CheckAxioms.lean
```

## References

- P. Erdős, *Some remarks on connected sets*, Bull. Amer. Math. Soc. 50 (1944), 442–446.
- P. Erdős, *Some of my favourite problems which recently have been solved*, 1982, 59–79.
- M. E. Rudin, *A connected subset of the plane*, Fund. Math. 46 (1958), 15–24.
- [Erdős Problem #910](https://www.erdosproblems.com/910)
