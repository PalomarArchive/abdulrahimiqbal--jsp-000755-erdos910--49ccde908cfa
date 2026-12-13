module

public import Erdos910.Cantor

/-!
# The Piecewise-Linear Tent Knaster Buckethandle Continuum $B_{\text{tent}} \subset \mathbb{R}^2$

This module constructs the explicit planar indecomposable continuum $B_{\text{tent}} \subseteq \mathbb{R}^2$
built from piecewise-linear tent arches over the Cantor set $\mathcal{C} \cap [0, 1/3]$, together with:
- Exact global 1-line linear inverse formulas on upper and lower arches;
- Compactness and connectedness of `BH := { p : EuclideanSpace ℝ (Fin 2) // p ∈ Btent }`;
- The explicit global shift homeomorphism `Phi : BH ≃ₜ BH`;
- Open side half-regions `sideLeft0` and `sideRight0`;
- The **Master Structure Theorem**: every proper subcontinuum `X ⊂neq BH` satisfies
  `∃ N s, (Phi^[N] '' X) ⊆ upperStrand s`;
- Corollaries: indecomposability of `BH`, exact characterization of composants `composant p` as
  dense equivalence classes intersecting any upper strand in countably many strands.
-/

@[expose] public section

namespace Erdos910

open scoped Topology

/-! ### 0. General point-set topology helpers -/

lemma isPreconnected_subset_left_or_right {X : Type*} [TopologicalSpace X] {s u v : Set X}
    (hs : IsPreconnected s) (hu : IsOpen u) (hv : IsOpen v) (huv : Disjoint u v)
    (hsub : s ⊆ u ∪ v) : s ⊆ u ∨ s ⊆ v := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  rw [Set.not_subset] at h1 h2
  rcases h1 with ⟨x, hxs, hxu⟩
  rcases h2 with ⟨y, hys, hyv⟩
  have hxv : x ∈ v := (hsub hxs).resolve_left hxu
  have hyu : y ∈ u := (hsub hys).resolve_right hyv
  rcases hs u v hu hv hsub ⟨y, hys, hyu⟩ ⟨x, hxs, hxv⟩ with ⟨z, _, hzu, hzv⟩
  exact Set.disjoint_left.mp huv hzu hzv

lemma continuousOn_union_of_isClosed {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {A B : Set X} (hA : IsClosed A) (hB : IsClosed B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) :
    ContinuousOn f (A ∪ B) := by
  rw [continuousOn_iff_continuous_domRestrict] at hfA hfB ⊢
  rw [continuous_iff_isClosed]
  intro F hF
  have h1 : IsClosed (A ∩ f ⁻¹' F) := by
    have hpre : IsClosed ((A.domRestrict f) ⁻¹' F) := hF.preimage hfA
    have himg := (hA.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hpre
    have heq : Subtype.val '' ((A.domRestrict f) ⁻¹' F) = A ∩ f ⁻¹' F := by
      ext x; constructor
      · rintro ⟨⟨a, ha⟩, hfa, rfl⟩; exact ⟨ha, hfa⟩
      · rintro ⟨ha, hfa⟩; exact ⟨⟨x, ha⟩, hfa, rfl⟩
    rwa [heq] at himg
  have h2 : IsClosed (B ∩ f ⁻¹' F) := by
    have hpre : IsClosed ((B.domRestrict f) ⁻¹' F) := hF.preimage hfB
    have himg := (hB.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hpre
    have heq : Subtype.val '' ((B.domRestrict f) ⁻¹' F) = B ∩ f ⁻¹' F := by
      ext x; constructor
      · rintro ⟨⟨b, hb⟩, hfb, rfl⟩; exact ⟨hb, hfb⟩
      · rintro ⟨hb, hfb⟩; exact ⟨⟨x, hb⟩, hfb, rfl⟩
    rwa [heq] at himg
  have h12 : IsClosed ((A ∪ B) ∩ f ⁻¹' F) := by
    rw [Set.union_inter_distrib_right]; exact h1.union h2
  have heq : ((A ∪ B).domRestrict f) ⁻¹' F =
      (Subtype.val : (A ∪ B : Set X) → X) ⁻¹' ((A ∪ B) ∩ f ⁻¹' F) := by
    ext ⟨x, hx⟩; exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
  rw [heq]
  exact h12.preimage continuous_subtype_val

/-! ### 1. Coordinates in `EuclideanSpace ℝ (Fin 2)` -/

/-- Construct `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

/-- First coordinate of a point in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def px (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 0

/-- Second coordinate of a point in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def py (p : EuclideanSpace ℝ (Fin 2)) : ℝ := p 1

@[simp] lemma px_pt2 (x y : ℝ) : px (pt2 x y) = x := by
  simp [px, pt2]

@[simp] lemma py_pt2 (x y : ℝ) : py (pt2 x y) = y := by
  simp [py, pt2]

lemma pt2_eta (p : EuclideanSpace ℝ (Fin 2)) : pt2 (px p) (py p) = p := by
  ext i; fin_cases i <;> simp [pt2, px, py]

lemma pt2_inj {x₁ y₁ x₂ y₂ : ℝ} (h : pt2 x₁ y₁ = pt2 x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by simpa using congrArg px h, by simpa using congrArg py h⟩

lemma smul_pt2 (a x y : ℝ) : a • pt2 x y = pt2 (a * x) (a * y) := by
  ext i; fin_cases i <;> simp [pt2]

lemma continuous_px : Continuous px :=
  (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

lemma continuous_py : Continuous py :=
  (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous

lemma continuous_pt2 {α : Type*} [TopologicalSpace α] {f g : α → ℝ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun a => pt2 (f a) (g a)) := by
  have hpi : Continuous (fun a => ![f a, g a]) := by
    refine continuous_pi fun i => ?_
    fin_cases i <;> simpa using ‹_›
  exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp hpi

lemma norm_pt2_le (x y : ℝ) : ‖pt2 x y‖ ≤ |x| + |y| := by
  have hsq : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
    simp [Fin.sum_univ_two, pt2, Real.norm_eq_abs, sq_abs]
  have hle : ‖pt2 x y‖ ^ 2 ≤ (|x| + |y|) ^ 2 := by
    rw [hsq]
    have hxy : 0 ≤ 2 * |x| * |y| := by positivity
    nlinarith [sq_abs x, sq_abs y]
  nlinarith [norm_nonneg (pt2 x y), abs_nonneg x, abs_nonneg y]

/-! ### 2. Piecewise-linear tent arches and exact recovery formulas -/

/-- Tent height profile `1 - |2t - 1|` on `[0, 1]`. -/
def tentH (t : ℝ) : ℝ := 1 - |2 * t - 1|

@[simp] lemma tentH_zero : tentH 0 = 0 := by unfold tentH; norm_num
@[simp] lemma tentH_one : tentH 1 = 0 := by unfold tentH; norm_num

lemma tentH_nonneg {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ tentH t := by
  unfold tentH
  have : |2 * t - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
  linarith

lemma tentH_pos_iff (t : ℝ) : 0 < tentH t ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold tentH
  rw [sub_pos, abs_lt]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

lemma tentH_le_one (t : ℝ) : tentH t ≤ 1 := by
  unfold tentH; linarith [abs_nonneg (2 * t - 1)]

lemma continuous_tentH : Continuous tentH := by
  unfold tentH; fun_prop

/-- Upper tent arch over `s : CantorSeq` parameterized by `t ∈ [0, 1]`. -/
noncomputable def upperArch (s : CantorSeq) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (cantorVal s + (1 - 2 * cantorVal s) * t) ((1 / 2 - cantorVal s) * tentH t)

/-- First lower tent arch (`k = 0`, in `[2/3, 1] × [-1/6, 0]`) over `s : CantorSeq`, `t ∈ [0, 1]`. -/
noncomputable def lowerArch1 (s : CantorSeq) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 ((1 - cantorVal s / 3) - (1 / 3 - 2 * (cantorVal s / 3)) * t)
    (-(1 / 6 - cantorVal s / 3) * tentH t)

/-- `k`-th lower tent arch (`k : ℕ`, scaled by `1 / 3^k`). -/
noncomputable def lowerArch (k : ℕ) (s : CantorSeq) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  ((1 : ℝ) / (3 : ℝ) ^ k) • lowerArch1 s t

lemma continuous_upperArch : Continuous (fun p : CantorSeq × ℝ => upperArch p.1 p.2) := by
  unfold upperArch
  have hc : Continuous (fun p : CantorSeq × ℝ => cantorVal p.1) :=
    continuous_cantorVal.comp continuous_fst
  have ht : Continuous (fun p : CantorSeq × ℝ => p.2) := continuous_snd
  refine continuous_pt2 ?_ ?_
  · exact hc.add ((continuous_const.sub (continuous_const.mul hc)).mul ht)
  · exact (continuous_const.sub hc).mul (continuous_tentH.comp ht)

lemma continuous_lowerArch1 : Continuous (fun p : CantorSeq × ℝ => lowerArch1 p.1 p.2) := by
  unfold lowerArch1
  have hc : Continuous (fun p : CantorSeq × ℝ => cantorVal p.1 / 3) :=
    (continuous_cantorVal.comp continuous_fst).div_const 3
  have ht : Continuous (fun p : CantorSeq × ℝ => p.2) := continuous_snd
  refine continuous_pt2 ?_ ?_
  · exact (continuous_const.sub hc).sub
      ((continuous_const.sub (continuous_const.mul hc)).mul ht)
  · exact ((continuous_const.sub hc).neg).mul (continuous_tentH.comp ht)

lemma continuous_lowerArch (k : ℕ) :
    Continuous (fun p : CantorSeq × ℝ => lowerArch k p.1 p.2) := by
  unfold lowerArch
  exact continuous_lowerArch1.const_smul ((1 : ℝ) / (3 : ℝ) ^ k)

@[simp] lemma upperArch_zero (s : CantorSeq) : upperArch s 0 = pt2 (cantorVal s) 0 := by
  simp [upperArch]

@[simp] lemma upperArch_one (s : CantorSeq) : upperArch s 1 = pt2 (1 - cantorVal s) 0 := by
  simp [upperArch]; congr 1; ring

@[simp] lemma lowerArch_zero_eq (s : CantorSeq) (t : ℝ) : lowerArch 0 s t = lowerArch1 s t := by
  simp [lowerArch]

lemma lowerArch_succ (k : ℕ) (s : CantorSeq) (t : ℝ) :
    lowerArch (k + 1) s t = ((1 : ℝ) / 3) • lowerArch k s t := by
  unfold lowerArch
  rw [smul_smul, pow_succ]
  congr 1; ring

lemma three_smul_lowerArch_succ (k : ℕ) (s : CantorSeq) (t : ℝ) :
    (3 : ℝ) • lowerArch (k + 1) s t = lowerArch k s t := by
  rw [lowerArch_succ, smul_smul]; norm_num

lemma lowerArch1_zero (s : CantorSeq) : lowerArch1 s 0 = upperArch (psi0 s) 1 := by
  simp only [lowerArch1, upperArch, tentH_zero, tentH_one, mul_zero, sub_zero, mul_one,
    cantorVal_psi0]
  congr 1; ring

lemma lowerArch1_one (s : CantorSeq) : lowerArch1 s 1 = upperArch (psi1 s) 1 := by
  simp only [lowerArch1, upperArch, tentH_one, mul_zero, mul_one, cantorVal_psi1]
  congr 1; ring

/-- Exact `CantorSeq` corresponding to the `t = 0` endpoint of `lowerArch (m + 1) s`. -/
def lowerEnd0 (m : ℕ) (s : CantorSeq) : CantorSeq :=
  psi0^[m] (psi1 (psi0 s))

/-- Exact `CantorSeq` corresponding to the `t = 1` endpoint of `lowerArch (m + 1) s`. -/
def lowerEnd1 (m : ℕ) (s : CantorSeq) : CantorSeq :=
  psi0^[m] (fun n => match n with | 0 => true | 1 => false | k + 2 => s k)

lemma cantorVal_lowerEnd0 (m : ℕ) (s : CantorSeq) :
    cantorVal (lowerEnd0 m s) = (1 - cantorVal s / 3) / (3 : ℝ) ^ (m + 1) := by
  unfold lowerEnd0
  rw [cantorVal_psi0_iter, cantorVal_psi1, cantorVal_psi0, pow_succ]
  ring

lemma cantorVal_lowerEnd1 (m : ℕ) (s : CantorSeq) :
    cantorVal (lowerEnd1 m s) = (2 / 3 + cantorVal s / 3) / (3 : ℝ) ^ (m + 1) := by
  unfold lowerEnd1
  rw [cantorVal_psi0_iter]
  have h1 : cantorVal (fun n => match n with | 0 => true | 1 => false | k + 2 => s k) =
      2 / 9 + cantorVal s / 9 := by
    rw [cantorVal_succ_eq]
    simp only [↓reduceIte]
    have h2 : cantorVal (fun n => match n + 1 with | 0 => true | 1 => false | k + 2 => s k) =
        cantorVal (psi0 s) := by
      congr 1; funext n; cases n <;> rfl
    rw [h2, cantorVal_psi0]
    ring
  rw [h1, pow_succ]
  ring

lemma lowerArch_succ_zero (m : ℕ) (s : CantorSeq) :
    lowerArch (m + 1) s 0 = upperArch (lowerEnd0 m s) 0 := by
  unfold lowerArch lowerArch1
  simp only [tentH_zero, mul_zero, sub_zero, smul_pt2, upperArch_zero, cantorVal_lowerEnd0]
  congr 1; ring

lemma lowerArch_succ_one (m : ℕ) (s : CantorSeq) :
    lowerArch (m + 1) s 1 = upperArch (lowerEnd1 m s) 0 := by
  unfold lowerArch lowerArch1
  simp only [tentH_one, mul_zero, mul_one, smul_pt2, upperArch_zero, cantorVal_lowerEnd1]
  congr 1; ring

/-- Every nonzero `u : CantorSeq` equals `lowerEnd0 m s` or `lowerEnd1 m s` for some `m, s`. -/
lemma eq_lowerEnd_of_ne_zero {u : CantorSeq} (hu : u ≠ fun _ => false) :
    ∃ (m : ℕ) (s : CantorSeq), u = lowerEnd0 m s ∨ u = lowerEnd1 m s := by
  have hex : ∃ n, u n = true := by
    by_contra h; push Not at h
    apply hu; funext n
    cases hn : u n <;> simp_all
  classical
  let m := Nat.find hex
  have hm : u m = true := Nat.find_spec hex
  have hlt : ∀ k < m, u k = false := fun k hk => by
    cases huk : u k
    · rfl
    · exact (Nat.find_min hex hk huk).elim
  have hpsi0 (v : CantorSeq) (k : ℕ) :
      (psi0^[m] v) k = if k < m then false else v (k - m) := by
    induction m generalizing k with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      cases k with
      | zero => simp [psi0]
      | succ k' =>
        simp only [psi0_succ]
        rw [ih k']
        by_cases hk : k' < r
        · simp [hk, show k' + 1 < r + 1 by omega]
        · have hnot : ¬ (k' + 1 < r + 1) := by omega
          simp [hk, hnot, show k' + 1 - (r + 1) = k' - r by omega]
  cases hm1 : u (m + 1)
  · refine ⟨m, fun k => u (m + 2 + k), Or.inr ?_⟩
    funext k
    unfold lowerEnd1
    rw [hpsi0]
    by_cases hk : k < m
    · simp [hk, hlt k hk]
    · simp only [hk, ↓reduceIte]
      rcases eq_or_lt_of_le (not_lt.mp hk) with rfl | hgt
      · simp [hm]
      · rcases eq_or_lt_of_le (show m + 1 ≤ k by omega) with rfl | hgt2
        · simp [show m + 1 - m = 1 by omega, hm1]
        · obtain ⟨r, hr⟩ : ∃ r, k - m = r + 2 := ⟨k - m - 2, by omega⟩
          rw [hr]; simp [show m + 2 + r = k by omega]
  · refine ⟨m, fun k => !(u (m + 2 + k)), Or.inl ?_⟩
    funext k
    unfold lowerEnd0
    rw [hpsi0]
    by_cases hk : k < m
    · simp [hk, hlt k hk]
    · simp only [hk, ↓reduceIte]
      rcases eq_or_lt_of_le (not_lt.mp hk) with rfl | hgt
      · simp [hm, psi1]
      · rcases eq_or_lt_of_le (show m + 1 ≤ k by omega) with rfl | hgt2
        · simp [show m + 1 - m = 1 by omega, hm1, psi1, psi0]
        · obtain ⟨r, hr⟩ : ∃ r, k - m = r + 2 := ⟨k - m - 2, by omega⟩
          rw [hr]; simp [psi1, psi0, show m + 2 + r = k by omega]

/-- Exact global recovery of `c = cantorVal s` on `upperArch s t`. -/
noncomputable def recoverUpperC (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 2 - |px p - 1 / 2| - py p

/-- Exact global recovery of `t` on `upperArch s t`. -/
noncomputable def recoverUpperT (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (px p - recoverUpperC p) / (1 - 2 * recoverUpperC p)

/-- Exact global recovery of `c' = cantorVal s / 3` on `lowerArch1 s t`. -/
noncomputable def recoverLower1C' (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 / 6 - |px p - 5 / 6| + py p

/-- Exact global recovery of `t` on `lowerArch1 s t`. -/
noncomputable def recoverLower1T (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ((1 - recoverLower1C' p) - px p) / (1 / 3 - 2 * recoverLower1C' p)

lemma recoverUpperC_upperArch (s : CantorSeq) (t : ℝ) :
    recoverUpperC (upperArch s t) = cantorVal s := by
  have hc : 0 < 1 / 2 - cantorVal s := by linarith [cantorVal_le_one_third s]
  unfold recoverUpperC upperArch tentH
  rw [px_pt2, py_pt2]
  have h1 : cantorVal s + (1 - 2 * cantorVal s) * t - 1 / 2 =
      (1 / 2 - cantorVal s) * (2 * t - 1) := by ring
  rw [h1, abs_mul, abs_of_pos hc]
  ring

lemma recoverUpperT_upperArch (s : CantorSeq) (t : ℝ) :
    recoverUpperT (upperArch s t) = t := by
  unfold recoverUpperT
  rw [recoverUpperC_upperArch]
  unfold upperArch
  rw [px_pt2]
  have hpos : (0 : ℝ) < 1 - 2 * cantorVal s := by linarith [cantorVal_le_one_third s]
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hpos.ne']

lemma upperArch_injective {s₁ s₂ : CantorSeq} {t₁ t₂ : ℝ}
    (h : upperArch s₁ t₁ = upperArch s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  have hc : cantorVal s₁ = cantorVal s₂ := by
    simpa [recoverUpperC_upperArch] using congrArg recoverUpperC h
  have ht : t₁ = t₂ := by
    simpa [recoverUpperT_upperArch] using congrArg recoverUpperT h
  exact ⟨cantorVal_injective hc, ht⟩

lemma recoverLower1C'_lowerArch1 (s : CantorSeq) (t : ℝ) :
    recoverLower1C' (lowerArch1 s t) = cantorVal s / 3 := by
  have hc : 0 < 1 / 6 - cantorVal s / 3 := by linarith [cantorVal_le_one_third s]
  unfold recoverLower1C' lowerArch1 tentH
  rw [px_pt2, py_pt2]
  have h1 : 1 - cantorVal s / 3 - (1 / 3 - 2 * (cantorVal s / 3)) * t - 5 / 6 =
      -(1 / 6 - cantorVal s / 3) * (2 * t - 1) := by ring
  rw [h1, abs_mul, abs_neg, abs_of_pos hc]
  ring

lemma recoverLower1T_lowerArch1 (s : CantorSeq) (t : ℝ) :
    recoverLower1T (lowerArch1 s t) = t := by
  unfold recoverLower1T
  rw [recoverLower1C'_lowerArch1]
  unfold lowerArch1
  rw [px_pt2]
  have hpos : (0 : ℝ) < 1 / 3 - 2 * (cantorVal s / 3) := by linarith [cantorVal_le_one_third s]
  have hnum : 1 - cantorVal s / 3 - (1 - cantorVal s / 3 - (1 / 3 - 2 * (cantorVal s / 3)) * t) =
      (1 / 3 - 2 * (cantorVal s / 3)) * t := by ring
  rw [hnum, mul_div_cancel_left₀ _ hpos.ne']

lemma lowerArch1_injective {s₁ s₂ : CantorSeq} {t₁ t₂ : ℝ}
    (h : lowerArch1 s₁ t₁ = lowerArch1 s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  have hc' : cantorVal s₁ / 3 = cantorVal s₂ / 3 := by
    simpa [recoverLower1C'_lowerArch1] using congrArg recoverLower1C' h
  have ht : t₁ = t₂ := by
    simpa [recoverLower1T_lowerArch1] using congrArg recoverLower1T h
  exact ⟨cantorVal_injective (by linarith), ht⟩

lemma lowerArch_injective {k : ℕ} {s₁ s₂ : CantorSeq} {t₁ t₂ : ℝ}
    (h : lowerArch k s₁ t₁ = lowerArch k s₂ t₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  unfold lowerArch at h
  have hpos : ((1 : ℝ) / (3 : ℝ) ^ k) ≠ 0 := by positivity
  exact lowerArch1_injective (smul_right_injective _ hpos h)

lemma py_upperArch_nonneg (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ py (upperArch s t) := by
  unfold upperArch; rw [py_pt2]
  exact mul_nonneg (by linarith [cantorVal_le_one_third s]) (tentH_nonneg ht)

lemma py_upperArch_pos_iff (s : CantorSeq) (t : ℝ) :
    0 < py (upperArch s t) ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold upperArch; rw [py_pt2]
  have hc : 0 < 1 / 2 - cantorVal s := by linarith [cantorVal_le_one_third s]
  rw [mul_pos_iff_of_pos_left hc, tentH_pos_iff]

lemma py_lowerArch1_nonpos (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    py (lowerArch1 s t) ≤ 0 := by
  unfold lowerArch1; rw [py_pt2]
  have hc : 0 ≤ 1 / 6 - cantorVal s / 3 := by linarith [cantorVal_le_one_third s]
  nlinarith [tentH_nonneg ht]

lemma py_lowerArch1_neg_iff (s : CantorSeq) (t : ℝ) :
    py (lowerArch1 s t) < 0 ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold lowerArch1; rw [py_pt2]
  have hc : 0 < 1 / 6 - cantorVal s / 3 := by linarith [cantorVal_le_one_third s]
  rw [neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hc, tentH_pos_iff]

lemma py_lowerArch_nonpos (k : ℕ) (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    py (lowerArch k s t) ≤ 0 := by
  unfold lowerArch
  have h : py (((1 : ℝ) / (3 : ℝ) ^ k) • lowerArch1 s t) =
      ((1 : ℝ) / (3 : ℝ) ^ k) * py (lowerArch1 s t) := rfl
  rw [h]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (py_lowerArch1_nonpos s ht)

lemma py_lowerArch_neg_iff (k : ℕ) (s : CantorSeq) (t : ℝ) :
    py (lowerArch k s t) < 0 ↔ t ∈ Set.Ioo (0 : ℝ) 1 := by
  unfold lowerArch
  have h : py (((1 : ℝ) / (3 : ℝ) ^ k) • lowerArch1 s t) =
      ((1 : ℝ) / (3 : ℝ) ^ k) * py (lowerArch1 s t) := rfl
  rw [h, mul_neg_iff]
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ k := by positivity
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
    · exact (py_lowerArch1_neg_iff s t).mp h2
    · linarith
  · intro ht; exact Or.inl ⟨hpos, (py_lowerArch1_neg_iff s t).mpr ht⟩

lemma px_lowerArch1_bounds (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 / 3 ≤ px (lowerArch1 s t) ∧ px (lowerArch1 s t) ≤ 1 := by
  unfold lowerArch1; rw [px_pt2]
  have h0 := cantorVal_nonneg s
  have h1 := cantorVal_le_one_third s
  have hpos : 0 ≤ 1 / 3 - 2 * (cantorVal s / 3) := by linarith
  constructor <;> nlinarith [ht.1, ht.2]

lemma px_lowerArch_bounds (k : ℕ) (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    2 / (3 : ℝ) ^ (k + 1) ≤ px (lowerArch k s t) ∧ px (lowerArch k s t) ≤ 1 / (3 : ℝ) ^ k := by
  unfold lowerArch
  have h : px (((1 : ℝ) / (3 : ℝ) ^ k) • lowerArch1 s t) =
      ((1 : ℝ) / (3 : ℝ) ^ k) * px (lowerArch1 s t) := rfl
  rw [h, pow_succ]
  have hb := px_lowerArch1_bounds s ht
  have hpos : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ k := by positivity
  constructor
  · calc 2 / ((3 : ℝ) ^ k * 3) = (1 / (3 : ℝ) ^ k) * (2 / 3) := by ring
      _ ≤ (1 / (3 : ℝ) ^ k) * px (lowerArch1 s t) := mul_le_mul_of_nonneg_left hb.1 hpos
  · calc (1 / (3 : ℝ) ^ k) * px (lowerArch1 s t) ≤ (1 / (3 : ℝ) ^ k) * 1 :=
        mul_le_mul_of_nonneg_left hb.2 hpos
      _ = 1 / (3 : ℝ) ^ k := mul_one _

lemma norm_lowerArch_le (k : ℕ) (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖lowerArch k s t‖ ≤ 2 / (3 : ℝ) ^ k := by
  have hx := px_lowerArch_bounds k s ht
  have hy0 := py_lowerArch_nonpos k s ht
  have hy1 : -(1 / (6 * (3 : ℝ) ^ k)) ≤ py (lowerArch k s t) := by
    have hpy : py (lowerArch k s t) =
        ((1 : ℝ) / (3 : ℝ) ^ k) * (-(1 / 6 - cantorVal s / 3) * tentH t) := by
      unfold lowerArch lowerArch1
      rw [smul_pt2, py_pt2]
    rw [hpy]
    have h1 : -(1 / 6 : ℝ) ≤ -(1 / 6 - cantorVal s / 3) * tentH t := by
      have hc0 := cantorVal_nonneg s
      have hc1 := cantorVal_le_one_third s
      nlinarith [tentH_nonneg ht, tentH_le_one t]
    have hpos : (0 : ℝ) ≤ 1 / (3 : ℝ) ^ k := by positivity
    calc -(1 / (6 * (3 : ℝ) ^ k)) = (1 / (3 : ℝ) ^ k) * (-(1 / 6)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 hpos
  have hnorm : ‖lowerArch k s t‖ ≤ |px (lowerArch k s t)| + |py (lowerArch k s t)| := by
    rw [← pt2_eta (lowerArch k s t)]; exact norm_pt2_le _ _
  have hax : |px (lowerArch k s t)| ≤ 1 / (3 : ℝ) ^ k := by
    rw [abs_of_nonneg (le_trans (by positivity) hx.1)]; exact hx.2
  have hay : |py (lowerArch k s t)| ≤ 1 / (6 * (3 : ℝ) ^ k) := by
    rw [abs_of_nonpos hy0]; linarith
  have h2 : 2 / (3 : ℝ) ^ k = 1 / (3 : ℝ) ^ k + 1 / (3 : ℝ) ^ k := by ring
  have h6 : 1 / (6 * (3 : ℝ) ^ k) ≤ 1 / (3 : ℝ) ^ k := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) k]
  linarith

lemma norm_upperArch_le (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖upperArch s t‖ ≤ 2 := by
  unfold upperArch
  refine le_trans (norm_pt2_le _ _) ?_
  have hc0 := cantorVal_nonneg s
  have hc1 := cantorVal_le_one_third s
  have hx0 : 0 ≤ cantorVal s + (1 - 2 * cantorVal s) * t := by nlinarith [ht.1]
  have hx1 : cantorVal s + (1 - 2 * cantorVal s) * t ≤ 1 := by nlinarith [ht.2]
  have hy0 : 0 ≤ (1 / 2 - cantorVal s) * tentH t :=
    mul_nonneg (by linarith) (tentH_nonneg ht)
  have hy1 : (1 / 2 - cantorVal s) * tentH t ≤ 1 / 2 := by
    nlinarith [tentH_nonneg ht, tentH_le_one t]
  rw [abs_of_nonneg hx0, abs_of_nonneg hy0]; linarith

/-! ### 3. The Buckethandle Continuum `Btent` and Subtype `BH` -/

/-- The upper half of the tent buckethandle. -/
def upperSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | ∃ s : CantorSeq, ∃ t ∈ Set.Icc (0 : ℝ) 1, p = upperArch s t }

/-- The `k`-th lower band of the tent buckethandle (`k = 0` is `[2/3, 1]`, `k ≥ 1` is `[2/3^{k+1}, 1/3^k]`). -/
def lowerSet (k : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  { p | ∃ s : CantorSeq, ∃ t ∈ Set.Icc (0 : ℝ) 1, p = lowerArch k s t }

/-- The tent Knaster buckethandle continuum in `EuclideanSpace ℝ (Fin 2)`. -/
def Btent : Set (EuclideanSpace ℝ (Fin 2)) :=
  upperSet ∪ ⋃ k : ℕ, lowerSet k

/-- The tent buckethandle as a topological/metric subtype. -/
abbrev BH := { p : EuclideanSpace ℝ (Fin 2) // p ∈ Btent }

lemma pt2_zero_mem_upperSet : pt2 0 0 ∈ upperSet :=
  ⟨fun _ => false, 0, ⟨le_rfl, zero_le_one⟩, by simp [upperArch, cantorVal_zero]⟩

lemma pt2_zero_mem_Btent : pt2 0 0 ∈ Btent := Or.inl pt2_zero_mem_upperSet

/-- The unique endpoint `(0, 0)` of `BH`. -/
noncomputable def originBH : BH := ⟨pt2 0 0, pt2_zero_mem_Btent⟩

lemma upperArch_mem_Btent (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    upperArch s t ∈ Btent := Or.inl ⟨s, t, ht, rfl⟩

lemma lowerArch_mem_Btent (k : ℕ) (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    lowerArch k s t ∈ Btent := Or.inr (Set.mem_iUnion.mpr ⟨k, s, t, ht, rfl⟩)

/-- Every point of `Btent` with `0 ≤ py p` lies in `upperSet`. -/
lemma mem_upperSet_of_nonneg_py {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Btent) (hy : 0 ≤ py p) :
    p ∈ upperSet := by
  rcases hp with h | h
  · exact h
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    have hy0 : py (lowerArch k s t) = 0 := le_antisymm (py_lowerArch_nonpos k s ht) hy
    have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
      rw [← py_lowerArch_neg_iff k s]; linarith
    have ht01 : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr rfl
        · exact (hnotoo ⟨h1, h2⟩).elim
    cases k with
    | zero =>
      rw [lowerArch_zero_eq]
      rcases ht01 with rfl | rfl
      · exact ⟨psi0 s, 1, ⟨zero_le_one, le_rfl⟩, lowerArch1_zero s⟩
      · exact ⟨psi1 s, 1, ⟨zero_le_one, le_rfl⟩, lowerArch1_one s⟩
    | succ m =>
      rcases ht01 with rfl | rfl
      · exact ⟨lowerEnd0 m s, 0, ⟨le_rfl, zero_le_one⟩, lowerArch_succ_zero m s⟩
      · exact ⟨lowerEnd1 m s, 0, ⟨le_rfl, zero_le_one⟩, lowerArch_succ_one m s⟩

lemma isCompact_upperSet : IsCompact upperSet := by
  have heq : upperSet = (fun p : CantorSeq × ℝ => upperArch p.1 p.2) ''
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext p; simp [upperSet, eq_comm]
  rw [heq]
  exact (isCompact_univ.prod isCompact_Icc).image continuous_upperArch

lemma isCompact_lowerSet (k : ℕ) : IsCompact (lowerSet k) := by
  have heq : lowerSet k = (fun p : CantorSeq × ℝ => lowerArch k p.1 p.2) ''
      (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext p; simp [lowerSet, eq_comm]
  rw [heq]
  exact (isCompact_univ.prod isCompact_Icc).image (continuous_lowerArch k)

lemma lowerSet_disjoint {k j : ℕ} (hkj : k ≠ j) : Disjoint (lowerSet k) (lowerSet j) := by
  rw [Set.disjoint_left]
  rintro p ⟨s₁, t₁, ht₁, rfl⟩ ⟨s₂, t₂, ht₂, heq⟩
  have h1 := px_lowerArch_bounds k s₁ ht₁
  have h2 := px_lowerArch_bounds j s₂ ht₂
  rw [heq] at h1
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · have hpow : (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ j :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
    have hdiv : 1 / (3 : ℝ) ^ j ≤ 1 / (3 : ℝ) ^ (k + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (k + 1) := by positivity
    have h2eq : 2 / (3 : ℝ) ^ (k + 1) = 1 / (3 : ℝ) ^ (k + 1) + 1 / (3 : ℝ) ^ (k + 1) := by ring
    linarith [h1.1, h2.2]
  · have hpow : (3 : ℝ) ^ (j + 1) ≤ (3 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
    have hdiv : 1 / (3 : ℝ) ^ k ≤ 1 / (3 : ℝ) ^ (j + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (j + 1) := by positivity
    have h2eq : 2 / (3 : ℝ) ^ (j + 1) = 1 / (3 : ℝ) ^ (j + 1) + 1 / (3 : ℝ) ^ (j + 1) := by ring
    linarith [h2.1, h1.2]

lemma isClosed_Btent : IsClosed Btent := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro p hp
  have hp0 : p ≠ pt2 0 0 := fun h => hp (h ▸ pt2_zero_mem_Btent)
  have hnpos : 0 < ‖p‖ := by
    have : p ≠ 0 := by
      intro h0; apply hp0; rw [h0]; ext i; fin_cases i <;> simp [pt2]
    exact norm_pos_iff.mpr this
  obtain ⟨K, hK⟩ : ∃ K : ℕ, 2 / (3 : ℝ) ^ K < ‖p‖ / 2 := by
    have htend : Filter.Tendsto (fun K : ℕ => (2 : ℝ) * (1 / 3 : ℝ) ^ K)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3)
        (by norm_num : (1 / 3 : ℝ) < 1)).const_mul 2
    rcases (Metric.tendsto_atTop.mp htend (‖p‖ / 2) (by linarith)) with ⟨K, hK⟩
    refine ⟨K, ?_⟩
    have := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    simpa [div_eq_mul_inv, one_div, inv_pow] using this
  let F : Set (EuclideanSpace ℝ (Fin 2)) := upperSet ∪ ⋃ k ∈ (Finset.range K : Set ℕ), lowerSet k
  have hFclosed : IsClosed F :=
    isCompact_upperSet.isClosed.union
      ((Finset.finite_toSet _).isClosed_biUnion fun k _ => (isCompact_lowerSet k).isClosed)
  have hpF : p ∉ F := fun h => hp (by
    rcases h with h | h
    · exact Or.inl h
    · rcases Set.mem_iUnion₂.mp h with ⟨k, _, hk⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨k, hk⟩))
  rcases Metric.isOpen_iff.mp hFclosed.isOpen_compl p hpF with ⟨r, hr, hball⟩
  refine ⟨min r (‖p‖ / 2), lt_min hr (by linarith), fun q hq hqB => ?_⟩
  rw [Metric.mem_ball] at hq
  have hqr : q ∈ Metric.ball p r := Metric.mem_ball.mpr (lt_of_lt_of_le hq (min_le_left _ _))
  have hqhalf : dist q p < ‖p‖ / 2 := lt_of_lt_of_le hq (min_le_right _ _)
  rcases hqB with hqu | hql
  · exact hball hqr (Or.inl hqu)
  · rcases Set.mem_iUnion.mp hql with ⟨k, s, t, ht, rfl⟩
    by_cases hk : k < K
    · exact hball hqr (Or.inr (Set.mem_iUnion₂.mpr ⟨k, by simpa using hk, s, t, ht, rfl⟩))
    · have hkge : K ≤ k := not_lt.mp hk
      have hpow : (3 : ℝ) ^ K ≤ (3 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hkge
      have hnorm : ‖lowerArch k s t‖ ≤ 2 / (3 : ℝ) ^ K :=
        le_trans (norm_lowerArch_le k s ht)
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow)
      have htri : ‖p‖ ≤ ‖lowerArch k s t‖ + dist (lowerArch k s t) p := by
        rw [dist_eq_norm]
        have hsub : ‖p‖ - ‖lowerArch k s t‖ ≤ ‖lowerArch k s t - p‖ := by
          rw [norm_sub_rev]; exact norm_sub_norm_le p _
        linarith
      linarith

lemma isCompact_Btent : IsCompact Btent := by
  refine Metric.isCompact_of_isClosed_isBounded isClosed_Btent ?_
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))]
  refine ⟨2, fun p hp => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases hp with ⟨s, t, ht, rfl⟩ | h
  · exact norm_upperArch_le s ht
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    refine le_trans (norm_lowerArch_le k s ht) ?_
    have : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ (by positivity)]
    linarith

instance : CompactSpace BH := isCompact_iff_compactSpace.mp isCompact_Btent

/-! ### 4. The Global Shift Homeomorphism `Phi : BH ≃ₜ BH` -/

lemma continuous_of_four_closed {X : Type*} [TopologicalSpace X] {f : BH → X}
    {A₁ A₂ A₃ A₄ : Set BH}
    (h1 : IsClosed A₁) (h2 : IsClosed A₂) (h3 : IsClosed A₃) (h4 : IsClosed A₄)
    (hcov : A₁ ∪ A₂ ∪ A₃ ∪ A₄ = Set.univ)
    (hc1 : ContinuousOn f A₁) (hc2 : ContinuousOn f A₂)
    (hc3 : ContinuousOn f A₃) (hc4 : ContinuousOn f A₄) :
    Continuous f := by
  rw [← continuousOn_univ, ← hcov]
  exact continuousOn_union_of_isClosed ((h1.union h2).union h3) h4
    (continuousOn_union_of_isClosed (h1.union h2) h3
      (continuousOn_union_of_isClosed h1 h2 hc1 hc2) hc3) hc4

/-- Piece formulas for the forward shift `phiFun` on `ℝ²` (inlined, no `let` bindings). -/
noncomputable def phiPieceLowSmall (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (3 : ℝ) • p

noncomputable def phiPieceLow0 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (3 * recoverLower1C' p + (1 - 2 * (3 * recoverLower1C' p)) * ((1 + recoverLower1T p) / 3))
    ((1 / 2 - 3 * recoverLower1C' p) * tentH ((1 + recoverLower1T p) / 3))

noncomputable def phiPieceUp0 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (3 * recoverUpperC p + (1 - 2 * (3 * recoverUpperC p)) * (recoverUpperT p / 3))
    ((1 / 2 - 3 * recoverUpperC p) * tentH (recoverUpperT p / 3))

noncomputable def phiPieceUp1 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2 ((1 - 3 * recoverUpperC p) + (1 - 2 * (1 - 3 * recoverUpperC p)) * (1 - recoverUpperT p / 3))
    ((1 / 2 - (1 - 3 * recoverUpperC p)) * tentH (1 - recoverUpperT p / 3))

/-- Explicit forward shift on `ℝ²` (well-defined and continuous on `Btent`). -/
noncomputable def phiFun (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if py p ≤ 0 then
    if px p ≤ 1 / 2 then phiPieceLowSmall p else phiPieceLow0 p
  else
    if recoverUpperC p ≤ 1 / 6 then phiPieceUp0 p else phiPieceUp1 p

/-- Piece formulas for the inverse shift `phiInvFun` on `ℝ²`. -/
noncomputable def phiInvPieceLow (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ((1 : ℝ) / 3) • p

noncomputable def phiInvPieceUp0 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (recoverUpperC p / 3 + (1 - 2 * (recoverUpperC p / 3)) * (3 * recoverUpperT p))
    ((1 / 2 - recoverUpperC p / 3) * tentH (3 * recoverUpperT p))

noncomputable def phiInvPieceUpMid (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2 ((1 - recoverUpperC p / 3) - (1 / 3 - 2 * (recoverUpperC p / 3)) * (3 * recoverUpperT p - 1))
    (-(1 / 6 - recoverUpperC p / 3) * tentH (3 * recoverUpperT p - 1))

noncomputable def phiInvPieceUp1 (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt2 ((1 / 3 - recoverUpperC p / 3) + (1 - 2 * (1 / 3 - recoverUpperC p / 3)) * (3 * (1 - recoverUpperT p)))
    ((1 / 2 - (1 / 3 - recoverUpperC p / 3)) * tentH (3 * (1 - recoverUpperT p)))

/-- Explicit inverse shift on `ℝ²`. -/
noncomputable def phiInvFun (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  if py p ≤ 0 then phiInvPieceLow p
  else if recoverUpperT p ≤ 1 / 3 then phiInvPieceUp0 p
  else if recoverUpperT p ≤ 2 / 3 then phiInvPieceUpMid p
  else phiInvPieceUp1 p

lemma phiPieceUp0_upperArch {s : CantorSeq} (hs : s 0 = false) (t : ℝ) :
    phiPieceUp0 (upperArch s t) = upperArch (psi s) (t / 3) := by
  unfold phiPieceUp0
  rw [recoverUpperC_upperArch, recoverUpperT_upperArch, ← cantorVal_psi_of_false hs]
  rfl

lemma phiPieceUp1_upperArch {s : CantorSeq} (hs : s 0 = true) (t : ℝ) :
    phiPieceUp1 (upperArch s t) = upperArch (psi s) (1 - t / 3) := by
  unfold phiPieceUp1
  rw [recoverUpperC_upperArch, recoverUpperT_upperArch, ← cantorVal_psi_of_true hs]
  rfl

lemma phiPieceLow0_lowerArch1 (s : CantorSeq) (t : ℝ) :
    phiPieceLow0 (lowerArch1 s t) = upperArch s ((1 + t) / 3) := by
  unfold phiPieceLow0
  rw [recoverLower1C'_lowerArch1, recoverLower1T_lowerArch1]
  have h3 : 3 * (cantorVal s / 3) = cantorVal s := by ring
  rw [h3]; rfl

lemma phiFun_lowerArch_succ (k : ℕ) (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiFun (lowerArch (k + 1) s t) = lowerArch k s t := by
  unfold phiFun
  have hy := py_lowerArch_nonpos (k + 1) s ht
  have hx : px (lowerArch (k + 1) s t) ≤ 1 / 2 := by
    have hb := (px_lowerArch_bounds (k + 1) s ht).2
    have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le k)))
    have hdiv : 1 / (3 : ℝ) ^ (k + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    linarith
  simp only [hy, hx, ↓reduceIte]
  exact three_smul_lowerArch_succ k s t

lemma phiFun_lowerArch0 (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiFun (lowerArch 0 s t) = upperArch s ((1 + t) / 3) := by
  rw [lowerArch_zero_eq]
  unfold phiFun
  have hy := py_lowerArch1_nonpos s ht
  have hx : ¬ px (lowerArch1 s t) ≤ 1 / 2 := by linarith [(px_lowerArch1_bounds s ht).1]
  simp only [hy, hx, ↓reduceIte]
  exact phiPieceLow0_lowerArch1 s t

lemma phiFun_upperArch_false {s : CantorSeq} (hs : s 0 = false) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiFun (upperArch s t) = upperArch (psi s) (t / 3) := by
  by_cases hy : py (upperArch s t) ≤ 0
  · have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
      rw [← py_upperArch_pos_iff s]; linarith
    have ht01 : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr rfl
        · exact (hnotoo ⟨h1, h2⟩).elim
    rcases ht01 with rfl | rfl
    · unfold phiFun
      have hx : px (upperArch s 0) ≤ 1 / 2 := by
        rw [upperArch_zero, px_pt2]; linarith [cantorVal_le_one_ninth_of_false hs]
      simp only [hy, hx, ↓reduceIte]
      simp only [phiPieceLowSmall, upperArch_zero, smul_pt2, zero_div,
        cantorVal_psi_of_false hs, mul_zero]
    · have h1 : upperArch s 1 = lowerArch 0 (psi s) 0 := by
        rw [lowerArch_zero_eq, lowerArch1_zero, psi0_psi hs]
      rw [h1, phiFun_lowerArch0 (psi s) ⟨le_rfl, zero_le_one⟩]
      norm_num
  · unfold phiFun
    have hc : recoverUpperC (upperArch s t) ≤ 1 / 6 := by
      rw [recoverUpperC_upperArch]; linarith [cantorVal_le_one_ninth_of_false hs]
    simp only [hy, hc, ↓reduceIte]
    exact phiPieceUp0_upperArch hs t

lemma phiFun_upperArch_true {s : CantorSeq} (hs : s 0 = true) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiFun (upperArch s t) = upperArch (psi s) (1 - t / 3) := by
  by_cases hy : py (upperArch s t) ≤ 0
  · have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
      rw [← py_upperArch_pos_iff s]; linarith
    have ht01 : t = 0 ∨ t = 1 := by
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | h2
        · exact Or.inr rfl
        · exact (hnotoo ⟨h1, h2⟩).elim
    rcases ht01 with rfl | rfl
    · unfold phiFun
      have hx : px (upperArch s 0) ≤ 1 / 2 := by
        rw [upperArch_zero, px_pt2]; linarith [cantorVal_le_one_third s]
      simp only [hy, hx, ↓reduceIte]
      simp only [phiPieceLowSmall, upperArch_zero, smul_pt2, zero_div, sub_zero,
        upperArch_one, cantorVal_psi_of_true hs, mul_zero]
      congr 1; ring
    · have h1 : upperArch s 1 = lowerArch 0 (psi s) 1 := by
        rw [lowerArch_zero_eq, lowerArch1_one, psi1_psi hs]
      rw [h1, phiFun_lowerArch0 (psi s) ⟨zero_le_one, le_rfl⟩]
      norm_num
  · unfold phiFun
    have hc : ¬ recoverUpperC (upperArch s t) ≤ 1 / 6 := by
      rw [recoverUpperC_upperArch]; linarith [cantorVal_ge_two_ninths_of_true hs]
    simp only [hy, hc, ↓reduceIte]
    exact phiPieceUp1_upperArch hs t

lemma phiInvFun_lowerArch (k : ℕ) (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    phiInvFun (lowerArch k s t) = lowerArch (k + 1) s t := by
  unfold phiInvFun
  simp only [py_lowerArch_nonpos k s ht, ↓reduceIte, phiInvPieceLow, lowerArch_succ]

lemma phiInvFun_upperArch_le_third (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    phiInvFun (upperArch s t) = upperArch (psi0 s) (3 * t) := by
  by_cases hy : py (upperArch s t) ≤ 0
  · have ht0 : t = 0 := by
      have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
        rw [← py_upperArch_pos_iff s]; linarith
      rcases eq_or_lt_of_le ht.1 with rfl | h1
      · rfl
      · exact (hnotoo ⟨h1, by linarith [ht.2]⟩).elim
    subst ht0
    unfold phiInvFun
    simp only [hy, ↓reduceIte]
    simp only [phiInvPieceLow, upperArch_zero, smul_pt2, mul_zero, cantorVal_psi0]
    congr 1; ring
  · unfold phiInvFun
    have ht1 : recoverUpperT (upperArch s t) ≤ 1 / 3 := by rw [recoverUpperT_upperArch]; exact ht.2
    simp only [hy, ht1, ↓reduceIte]
    unfold phiInvPieceUp0
    rw [recoverUpperC_upperArch, recoverUpperT_upperArch, ← cantorVal_psi0]
    rfl

lemma phiInvFun_upperArch_mid (s : CantorSeq) {t : ℝ} (ht : t ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    phiInvFun (upperArch s t) = lowerArch 0 s (3 * t - 1) := by
  have hy : ¬ py (upperArch s t) ≤ 0 := by
    have := (py_upperArch_pos_iff s t).mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    linarith
  unfold phiInvFun
  simp only [hy, ↓reduceIte, recoverUpperT_upperArch]
  rcases eq_or_lt_of_le ht.1 with rfl | hlt
  · simp only [le_refl, ↓reduceIte]
    unfold phiInvPieceUp0
    rw [recoverUpperC_upperArch, recoverUpperT_upperArch, lowerArch_zero_eq,
      show 3 * (1 / 3 : ℝ) - 1 = 0 by norm_num, lowerArch1_zero,
      show 3 * (1 / 3 : ℝ) = 1 by norm_num, ← cantorVal_psi0]
    rfl
  · have hnot : ¬ t ≤ 1 / 3 := not_le.mpr hlt
    simp only [hnot, ht.2, ↓reduceIte]
    unfold phiInvPieceUpMid
    rw [recoverUpperC_upperArch, recoverUpperT_upperArch, lowerArch_zero_eq]
    rfl

lemma phiInvFun_upperArch_ge_two_thirds (s : CantorSeq) {t : ℝ}
    (ht : t ∈ Set.Icc (2 / 3 : ℝ) 1) :
    phiInvFun (upperArch s t) = upperArch (psi1 s) (3 * (1 - t)) := by
  by_cases hy : py (upperArch s t) ≤ 0
  · have ht1 : t = 1 := by
      have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
        rw [← py_upperArch_pos_iff s]; linarith
      rcases eq_or_lt_of_le ht.2 with rfl | h2
      · rfl
      · exact (hnotoo ⟨by linarith [ht.1], h2⟩).elim
    subst ht1
    unfold phiInvFun
    simp only [hy, ↓reduceIte]
    simp only [phiInvPieceLow, upperArch_one, smul_pt2, sub_self, mul_zero,
      upperArch_zero, cantorVal_psi1]
    congr 1; ring
  · unfold phiInvFun
    have hnot1 : ¬ t ≤ 1 / 3 := by linarith [ht.1]
    simp only [hy, ↓reduceIte, recoverUpperT_upperArch, hnot1]
    rcases eq_or_lt_of_le ht.1 with rfl | hlt
    · simp only [le_refl, ↓reduceIte]
      unfold phiInvPieceUpMid
      rw [recoverUpperC_upperArch, recoverUpperT_upperArch,
        show 3 * (2 / 3 : ℝ) - 1 = 1 by norm_num,
        show 3 * (1 - (2 / 3 : ℝ)) = 1 by norm_num]
      exact lowerArch1_one s
    · have hnot2 : ¬ t ≤ 2 / 3 := not_le.mpr hlt
      simp only [hnot2, ↓reduceIte]
      unfold phiInvPieceUp1
      rw [recoverUpperC_upperArch, recoverUpperT_upperArch, ← cantorVal_psi1]
      rfl

lemma phiFun_mem_Btent {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Btent) :
    phiFun p ∈ Btent := by
  rcases hp with ⟨s, t, ht, rfl⟩ | h
  · cases hs : s 0
    · rw [phiFun_upperArch_false hs ht]
      exact upperArch_mem_Btent _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · rw [phiFun_upperArch_true hs ht]
      exact upperArch_mem_Btent _ ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    cases k with
    | zero =>
      rw [phiFun_lowerArch0 s ht]
      exact upperArch_mem_Btent _ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    | succ k =>
      rw [phiFun_lowerArch_succ k s ht]
      exact lowerArch_mem_Btent k s ht

lemma phiInvFun_mem_Btent {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Btent) :
    phiInvFun p ∈ Btent := by
  rcases hp with ⟨s, t, ht, rfl⟩ | h
  · by_cases h1 : t ≤ 1 / 3
    · rw [phiInvFun_upperArch_le_third s ⟨ht.1, h1⟩]
      exact upperArch_mem_Btent _ ⟨by linarith [ht.1], by linarith⟩
    · by_cases h2 : t ≤ 2 / 3
      · rw [phiInvFun_upperArch_mid s ⟨by linarith, h2⟩]
        exact lowerArch_mem_Btent 0 s ⟨by linarith, by linarith⟩
      · rw [phiInvFun_upperArch_ge_two_thirds s ⟨by linarith, ht.2⟩]
        exact upperArch_mem_Btent _ ⟨by linarith [ht.2], by linarith⟩
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    rw [phiInvFun_lowerArch k s ht]
    exact lowerArch_mem_Btent (k + 1) s ht

lemma phiInvFun_phiFun {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Btent) :
    phiInvFun (phiFun p) = p := by
  rcases hp with ⟨s, t, ht, rfl⟩ | h
  · cases hs : s 0
    · rw [phiFun_upperArch_false hs ht,
        phiInvFun_upperArch_le_third _ ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        psi0_psi hs]
      congr 1; ring
    · rw [phiFun_upperArch_true hs ht,
        phiInvFun_upperArch_ge_two_thirds _ ⟨by linarith [ht.2], by linarith [ht.1]⟩,
        psi1_psi hs]
      congr 1; ring
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    cases k with
    | zero =>
      rw [phiFun_lowerArch0 s ht,
        phiInvFun_upperArch_mid s ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      congr 1; ring
    | succ k =>
      rw [phiFun_lowerArch_succ k s ht, phiInvFun_lowerArch k s ht]

lemma phiFun_phiInvFun {p : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ Btent) :
    phiFun (phiInvFun p) = p := by
  rcases hp with ⟨s, t, ht, rfl⟩ | h
  · by_cases h1 : t ≤ 1 / 3
    · rw [phiInvFun_upperArch_le_third s ⟨ht.1, h1⟩,
        phiFun_upperArch_false (psi0_zero s) ⟨by linarith [ht.1], by linarith⟩,
        psi_psi0]
      congr 1; ring
    · by_cases h2 : t ≤ 2 / 3
      · rw [phiInvFun_upperArch_mid s ⟨by linarith, h2⟩,
          phiFun_lowerArch0 s ⟨by linarith, by linarith⟩]
        congr 1; ring
      · rw [phiInvFun_upperArch_ge_two_thirds s ⟨by linarith, ht.2⟩,
          phiFun_upperArch_true (psi1_zero s) ⟨by linarith [ht.2], by linarith⟩,
          psi_psi1]
        congr 1; ring
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    rw [phiInvFun_lowerArch k s ht, phiFun_lowerArch_succ k s ht]

lemma continuous_recoverUpperC : Continuous recoverUpperC := by
  unfold recoverUpperC
  exact (continuous_const.sub ((continuous_px.sub continuous_const).abs)).sub continuous_py

lemma continuous_recoverLower1C' : Continuous recoverLower1C' := by
  unfold recoverLower1C'
  exact (continuous_const.sub ((continuous_px.sub continuous_const).abs)).add continuous_py

lemma continuousOn_recoverUpperT :
    ContinuousOn recoverUpperT { p | recoverUpperC p ≤ 1 / 3 } := by
  unfold recoverUpperT
  refine ContinuousOn.div (continuous_px.continuousOn.sub continuous_recoverUpperC.continuousOn)
    (continuousOn_const.sub (continuousOn_const.mul continuous_recoverUpperC.continuousOn)) ?_
  intro p hp
  have hle : recoverUpperC p ≤ 1 / 3 := hp
  linarith

lemma continuousOn_recoverLower1T :
    ContinuousOn recoverLower1T { p | recoverLower1C' p ≤ 1 / 9 } := by
  unfold recoverLower1T
  refine ContinuousOn.div
    ((continuousOn_const.sub continuous_recoverLower1C'.continuousOn).sub continuous_px.continuousOn)
    (continuousOn_const.sub (continuousOn_const.mul continuous_recoverLower1C'.continuousOn)) ?_
  intro p hp
  have hle : recoverLower1C' p ≤ 1 / 9 := hp
  linarith

lemma continuous_phiFun_restrict :
    Continuous (fun p : BH => (⟨phiFun p.1, phiFun_mem_Btent p.2⟩ : BH)) := by
  rw [continuous_induced_rng]
  have hB (p : BH) :
      p ∈ ({ q : BH | py q.1 ≤ 0 ∧ px q.1 ≤ 1 / 3 } : Set BH) ∪
          { q : BH | py q.1 ≤ 0 ∧ 2 / 3 ≤ px q.1 } ∪
          { q : BH | 0 ≤ py q.1 ∧ recoverUpperC q.1 ≤ 1 / 9 } ∪
          { q : BH | 0 ≤ py q.1 ∧ 2 / 9 ≤ recoverUpperC q.1 } := by
    rcases p with ⟨x, hx⟩
    rcases hx with ⟨s, t, ht, rfl⟩ | h
    · have hy := py_upperArch_nonneg s ht
      cases hs : s 0
      · left; right; exact ⟨hy, by dsimp only; rw [recoverUpperC_upperArch]; exact cantorVal_le_one_ninth_of_false hs⟩
      · right; exact ⟨hy, by dsimp only; rw [recoverUpperC_upperArch]; exact cantorVal_ge_two_ninths_of_true hs⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
      have hy := py_lowerArch_nonpos k s ht
      cases k with
      | zero =>
        left; left; right
        refine ⟨hy, ?_⟩
        dsimp only; rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds s ht).1
      | succ k =>
        left; left; left
        refine ⟨hy, ?_⟩
        dsimp only
        have hb := (px_lowerArch_bounds (k + 1) s ht).2
        have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le k))
        exact le_trans hb (one_div_le_one_div_of_le (by norm_num) h3)
  have hcov : ({ q : BH | py q.1 ≤ 0 ∧ px q.1 ≤ 1 / 3 } : Set BH) ∪
      { q : BH | py q.1 ≤ 0 ∧ 2 / 3 ≤ px q.1 } ∪
      { q : BH | 0 ≤ py q.1 ∧ recoverUpperC q.1 ≤ 1 / 9 } ∪
      { q : BH | 0 ≤ py q.1 ∧ 2 / 9 ≤ recoverUpperC q.1 } = Set.univ :=
    Set.eq_univ_of_forall hB
  have hpx : Continuous (fun q : BH => px q.1) := continuous_px.comp continuous_subtype_val
  have hpy : Continuous (fun q : BH => py q.1) := continuous_py.comp continuous_subtype_val
  have hrc : Continuous (fun q : BH => recoverUpperC q.1) :=
    continuous_recoverUpperC.comp continuous_subtype_val
  refine continuous_of_four_closed
    ((isClosed_le hpy continuous_const).inter (isClosed_le hpx continuous_const))
    ((isClosed_le hpy continuous_const).inter (isClosed_le continuous_const hpx))
    ((isClosed_le continuous_const hpy).inter (isClosed_le hrc continuous_const))
    ((isClosed_le continuous_const hpy).inter (isClosed_le continuous_const hrc))
    hcov ?_ ?_ ?_ ?_
  · -- Piece 1: `py ≤ 0 ∧ px ≤ 1/3`
    have hcont : Continuous (fun q : BH => phiPieceLowSmall q.1) := by
      unfold phiPieceLowSmall
      exact continuous_subtype_val.const_smul (3 : ℝ)
    refine hcont.continuousOn.congr fun q hq => ?_
    change phiFun q.1 = phiPieceLowSmall q.1
    unfold phiFun
    have hyq : py q.1 ≤ 0 := hq.1
    have hxq : px q.1 ≤ 1 / 3 := hq.2
    have hx : px q.1 ≤ 1 / 2 := by linarith
    simp only [hyq, hx, ↓reduceIte]
  · -- Piece 2: `py ≤ 0 ∧ 2/3 ≤ px`
    have hsub : Set.MapsTo (Subtype.val : BH → EuclideanSpace ℝ (Fin 2))
        { q : BH | py q.1 ≤ 0 ∧ 2 / 3 ≤ px q.1 } { p | recoverLower1C' p ≤ 1 / 9 } := by
      rintro ⟨x, hx⟩ ⟨hy, hpx⟩
      dsimp only at hy hpx ⊢
      rcases hx with ⟨s, t, ht, rfl⟩ | h
      · have ht1 : t = 1 := by
          have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff s]; linarith
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · rw [upperArch_zero, px_pt2] at hpx; linarith [cantorVal_le_one_third s]
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · rfl
            · exact (hnotoo ⟨h1, h2⟩).elim
        subst ht1
        cases hs : s 0
        · have heq : upperArch s 1 = lowerArch1 (psi s) 0 := by
            rw [lowerArch1_zero, psi0_psi hs]
          change recoverLower1C' (upperArch s 1) ≤ 1 / 9
          rw [heq, recoverLower1C'_lowerArch1]; linarith [cantorVal_le_one_third (psi s)]
        · have heq : upperArch s 1 = lowerArch1 (psi s) 1 := by
            rw [lowerArch1_one, psi1_psi hs]
          change recoverLower1C' (upperArch s 1) ≤ 1 / 9
          rw [heq, recoverLower1C'_lowerArch1]; linarith [cantorVal_le_one_third (psi s)]
      · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
        cases k with
        | zero =>
          change recoverLower1C' (lowerArch 0 s t) ≤ 1 / 9
          rw [lowerArch_zero_eq, recoverLower1C'_lowerArch1]
          linarith [cantorVal_le_one_third s]
        | succ k =>
          have hb := (px_lowerArch_bounds (k + 1) s ht).2
          have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le k))
          have hdiv : 1 / (3 : ℝ) ^ (k + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
          linarith
    have hcont : ContinuousOn (fun q : BH => phiPieceLow0 q.1)
        { q : BH | py q.1 ≤ 0 ∧ 2 / 3 ≤ px q.1 } := by
      have hc' : ContinuousOn (fun q : BH => recoverLower1C' q.1)
          { q : BH | py q.1 ≤ 0 ∧ 2 / 3 ≤ px q.1 } :=
        (continuous_recoverLower1C'.comp continuous_subtype_val).continuousOn
      have ht' : ContinuousOn (fun q : BH => recoverLower1T q.1)
          { q : BH | py q.1 ≤ 0 ∧ 2 / 3 ≤ px q.1 } :=
        continuousOn_recoverLower1T.comp continuous_subtype_val.continuousOn hsub
      unfold phiPieceLow0
      refine (continuous_pt2 continuous_fst continuous_snd).continuousOn.comp
        (ContinuousOn.prodMk ?_ ?_) (fun _ _ => Set.mem_univ _)
      · exact (continuousOn_const.mul hc').add
          ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul hc'))).mul
            ((continuousOn_const.add ht').div_const 3))
      · exact (continuousOn_const.sub (continuousOn_const.mul hc')).mul
          (continuous_tentH.continuousOn.comp ((continuousOn_const.add ht').div_const 3)
            (fun _ _ => Set.mem_univ _))
    refine hcont.congr fun q hq => ?_
    change phiFun q.1 = phiPieceLow0 q.1
    unfold phiFun
    have hx : ¬ px q.1 ≤ 1 / 2 := by linarith [hq.2]
    simp only [hq.1, hx, ↓reduceIte]
  · -- Piece 3: `0 ≤ py ∧ recoverUpperC ≤ 1/9`
    have hsub : Set.MapsTo (Subtype.val : BH → EuclideanSpace ℝ (Fin 2))
        { q : BH | 0 ≤ py q.1 ∧ recoverUpperC q.1 ≤ 1 / 9 } { p | recoverUpperC p ≤ 1 / 3 } :=
      fun _ hq => by change recoverUpperC _ ≤ 1 / 3; linarith [hq.2]
    have hcont : ContinuousOn (fun q : BH => phiPieceUp0 q.1)
        { q : BH | 0 ≤ py q.1 ∧ recoverUpperC q.1 ≤ 1 / 9 } := by
      have hc : ContinuousOn (fun q : BH => recoverUpperC q.1)
          { q : BH | 0 ≤ py q.1 ∧ recoverUpperC q.1 ≤ 1 / 9 } := hrc.continuousOn
      have ht : ContinuousOn (fun q : BH => recoverUpperT q.1)
          { q : BH | 0 ≤ py q.1 ∧ recoverUpperC q.1 ≤ 1 / 9 } :=
        continuousOn_recoverUpperT.comp continuous_subtype_val.continuousOn hsub
      unfold phiPieceUp0
      refine (continuous_pt2 continuous_fst continuous_snd).continuousOn.comp
        (ContinuousOn.prodMk ?_ ?_) (fun _ _ => Set.mem_univ _)
      · exact (continuousOn_const.mul hc).add
          ((continuousOn_const.sub (continuousOn_const.mul (continuousOn_const.mul hc))).mul
            (ht.div_const 3))
      · exact (continuousOn_const.sub (continuousOn_const.mul hc)).mul
          (continuous_tentH.continuousOn.comp (ht.div_const 3) (fun _ _ => Set.mem_univ _))
    refine hcont.congr fun ⟨x, hx⟩ ⟨hy, hc⟩ => ?_
    dsimp only at hy hc
    rcases mem_upperSet_of_nonneg_py hx hy with ⟨s, t, ht, rfl⟩
    have hs : s 0 = false := by
      cases hs0 : s 0
      · rfl
      · rw [recoverUpperC_upperArch] at hc
        linarith [cantorVal_ge_two_ninths_of_true hs0]
    change phiFun (upperArch s t) = phiPieceUp0 (upperArch s t)
    rw [phiFun_upperArch_false hs ht, phiPieceUp0_upperArch hs t]
  · -- Piece 4: `0 ≤ py ∧ 2/9 ≤ recoverUpperC`
    have hsub : Set.MapsTo (Subtype.val : BH → EuclideanSpace ℝ (Fin 2))
        { q : BH | 0 ≤ py q.1 ∧ 2 / 9 ≤ recoverUpperC q.1 } { p | recoverUpperC p ≤ 1 / 3 } := by
      rintro ⟨x, hx⟩ ⟨hy, _⟩
      dsimp only at hy ⊢
      rcases mem_upperSet_of_nonneg_py hx hy with ⟨s, t, _, rfl⟩
      change recoverUpperC (upperArch s t) ≤ 1 / 3
      rw [recoverUpperC_upperArch]; exact cantorVal_le_one_third s
    have hcont : ContinuousOn (fun q : BH => phiPieceUp1 q.1)
        { q : BH | 0 ≤ py q.1 ∧ 2 / 9 ≤ recoverUpperC q.1 } := by
      have hc : ContinuousOn (fun q : BH => recoverUpperC q.1)
          { q : BH | 0 ≤ py q.1 ∧ 2 / 9 ≤ recoverUpperC q.1 } := hrc.continuousOn
      have ht : ContinuousOn (fun q : BH => recoverUpperT q.1)
          { q : BH | 0 ≤ py q.1 ∧ 2 / 9 ≤ recoverUpperC q.1 } :=
        continuousOn_recoverUpperT.comp continuous_subtype_val.continuousOn hsub
      unfold phiPieceUp1
      refine (continuous_pt2 continuous_fst continuous_snd).continuousOn.comp
        (ContinuousOn.prodMk ?_ ?_) (fun _ _ => Set.mem_univ _)
      · exact (continuousOn_const.sub (continuousOn_const.mul hc)).add
          ((continuousOn_const.sub (continuousOn_const.mul
            (continuousOn_const.sub (continuousOn_const.mul hc)))).mul
            (continuousOn_const.sub (ht.div_const 3)))
      · exact (continuousOn_const.sub
            (continuousOn_const.sub (continuousOn_const.mul hc))).mul
          (continuous_tentH.continuousOn.comp
            (continuousOn_const.sub (ht.div_const 3)) (fun _ _ => Set.mem_univ _))
    refine hcont.congr fun ⟨x, hx⟩ ⟨hy, hc⟩ => ?_
    dsimp only at hy hc
    rcases mem_upperSet_of_nonneg_py hx hy with ⟨s, t, ht, rfl⟩
    have hs : s 0 = true := by
      cases hs0 : s 0
      · rw [recoverUpperC_upperArch] at hc
        linarith [cantorVal_le_one_ninth_of_false hs0]
      · rfl
    change phiFun (upperArch s t) = phiPieceUp1 (upperArch s t)
    rw [phiFun_upperArch_true hs ht, phiPieceUp1_upperArch hs t]

/-- The global shift homeomorphism `Phi : BH ≃ₜ BH`. -/
noncomputable def Phi : BH ≃ₜ BH :=
  Continuous.homeoOfEquivCompactToT2
    (f := {
      toFun := fun p => ⟨phiFun p.1, phiFun_mem_Btent p.2⟩
      invFun := fun p => ⟨phiInvFun p.1, phiInvFun_mem_Btent p.2⟩
      left_inv := fun p => Subtype.ext (phiInvFun_phiFun p.2)
      right_inv := fun p => Subtype.ext (phiFun_phiInvFun p.2)
    })
    continuous_phiFun_restrict

@[simp] lemma Phi_apply_val (p : BH) : (Phi p).1 = phiFun p.1 := rfl
@[simp] lemma Phi_symm_apply_val (p : BH) : (Phi.symm p).1 = phiInvFun p.1 := rfl

@[simp] lemma Phi_symm_iter_apply_iter (k : ℕ) (p : BH) :
    (Phi.symm^[k]) ((Phi^[k]) p) = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Phi.symm_apply_apply, ih]

@[simp] lemma Phi_iter_apply_symm_iter (k : ℕ) (p : BH) :
    (Phi^[k]) ((Phi.symm^[k]) p) = p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', Phi.apply_symm_apply, ih]

/-- Helper constructor for points on upper arches inside `BH`. -/
noncomputable def uPt (s : CantorSeq) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : BH :=
  ⟨upperArch s t, upperArch_mem_Btent s ht⟩

/-- Helper constructor for points on lower arches inside `BH`. -/
noncomputable def lPt (k : ℕ) (s : CantorSeq) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : BH :=
  ⟨lowerArch k s t, lowerArch_mem_Btent k s ht⟩

/-- The single closed upper strand `upperStrand s = { upperArch s t | t ∈ [0, 1] }` in `BH`. -/
def upperStrand (s : CantorSeq) : Set BH :=
  { p | ∃ t ∈ Set.Icc (0 : ℝ) 1, p.1 = upperArch s t }

lemma isCompact_upperStrand (s : CantorSeq) : IsCompact (upperStrand s) := by
  have heq : upperStrand s = (fun t : Set.Icc (0 : ℝ) 1 => uPt s t.1 t.2) '' Set.univ := by
    ext ⟨x, hx⟩; simp [upperStrand, uPt, eq_comm]
  rw [heq]
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => uPt s t.1 t.2) := by
    rw [continuous_induced_rng]
    exact continuous_upperArch.comp (continuous_const.prodMk continuous_subtype_val)
  exact isCompact_univ.image hcont

lemma isConnected_upperStrand (s : CantorSeq) : IsConnected (upperStrand s) := by
  have heq : upperStrand s = (fun t : Set.Icc (0 : ℝ) 1 => uPt s t.1 t.2) '' Set.univ := by
    ext ⟨x, hx⟩; simp [upperStrand, uPt, eq_comm]
  rw [heq]
  have hcont : Continuous (fun t : Set.Icc (0 : ℝ) 1 => uPt s t.1 t.2) := by
    rw [continuous_induced_rng]
    exact continuous_upperArch.comp (continuous_const.prodMk continuous_subtype_val)
  have : ConnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.connectedSpace (isConnected_Icc (zero_le_one : (0 : ℝ) ≤ 1))
  exact isConnected_univ.image _ hcont.continuousOn

lemma Phi_image_upperStrand_subset (s : CantorSeq) :
    Phi '' upperStrand s ⊆ upperStrand (psi s) := by
  rintro _ ⟨⟨x, hx⟩, ⟨t, ht, rfl⟩, rfl⟩
  cases hs : s 0
  · refine ⟨t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
    simpa [Phi_apply_val] using phiFun_upperArch_false hs ht
  · refine ⟨1 - t / 3, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    simpa [Phi_apply_val] using phiFun_upperArch_true hs ht

lemma Phi_iter_upperArch {w : List Bool} {s : CantorSeq} (hs : s ∈ Cyl w)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ((Phi^[w.length]) (uPt s t ht)).1 = upperArch (psi^[w.length] s) (iterAngle w t) := by
  induction n : w.length generalizing w s t with
  | zero =>
    have hw := List.eq_nil_of_length_eq_zero n
    subst hw; simp [uPt]
  | succ k ih =>
    cases w with
    | nil => simp at n
    | cons b w' =>
      have hn : w'.length = k := by simpa using n
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      cases b
      · have hs0 : s 0 = false := (mem_cyl_cons_iff.mp hs).1
        have hpsi : psi s ∈ Cyl w' := psi_mem_cyl_of_cons_false hs
        have hstep : Phi (uPt s t ht) =
            uPt (psi s) (t / 3) ⟨by linarith [ht.1], by linarith [ht.2]⟩ := by
          apply Subtype.ext
          simpa [Phi_apply_val, uPt] using phiFun_upperArch_false hs0 ht
        rw [hstep, iterAngle_cons_false]
        exact ih hpsi ⟨by linarith [ht.1], by linarith [ht.2]⟩ hn
      · have hs0 : s 0 = true := (mem_cyl_cons_iff.mp hs).1
        have hpsi : psi s ∈ Cyl (w'.map (!·)) := psi_mem_cyl_of_cons_true hs
        have hstep : Phi (uPt s t ht) =
            uPt (psi s) (1 - t / 3) ⟨by linarith [ht.2], by linarith [ht.1]⟩ := by
          apply Subtype.ext
          simpa [Phi_apply_val, uPt] using phiFun_upperArch_true hs0 ht
        rw [hstep, iterAngle_cons_true]
        exact ih hpsi ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using hn)

lemma Phi_originBH : Phi originBH = originBH := by
  apply Subtype.ext
  have h0 : originBH = uPt (fun _ => false) 0 ⟨le_rfl, zero_le_one⟩ := by
    apply Subtype.ext; simp [originBH, uPt, upperArch_zero, cantorVal_zero]
  rw [h0]
  simp only [Phi_apply_val, uPt]
  rw [phiFun_upperArch_false rfl ⟨le_rfl, zero_le_one⟩, zero_div]
  have hpsi0 : psi (fun _ => false) = fun _ => false := by funext n; rfl
  rw [hpsi0]

lemma Phi_symm_originBH : Phi.symm originBH = originBH := by
  have h := congrArg Phi.symm Phi_originBH
  rw [Phi.symm_apply_apply] at h
  exact h.symm

/-- Every point `p ≠ originBH` eventually lands in the open upper region `py > 0` under `Phi^[N]`. -/
lemma exists_iter_py_pos {p : BH} (hp : p ≠ originBH) :
    ∃ N : ℕ, 0 < py ((Phi^[N] p).1) := by
  rcases p with ⟨x, hx⟩
  rcases hx with ⟨s, t, ht, rfl⟩ | h
  · by_cases hoo : t ∈ Set.Ioo (0 : ℝ) 1
    · exact ⟨0, (py_upperArch_pos_iff s t).mpr hoo⟩
    · have ht01 : t = 0 ∨ t = 1 := by
        rcases eq_or_lt_of_le ht.1 with rfl | h1
        · exact Or.inl rfl
        · rcases eq_or_lt_of_le ht.2 with rfl | h2
          · exact Or.inr rfl
          · exact (hoo ⟨h1, h2⟩).elim
      rcases ht01 with rfl | rfl
      · have hsne : s ≠ fun _ => false := by
          intro h0; apply hp; apply Subtype.ext
          simp [originBH, h0, upperArch, cantorVal_zero]
        rcases eq_lowerEnd_of_ne_zero hsne with ⟨m, s', rfl | rfl⟩
        · have heq : (⟨upperArch (lowerEnd0 m s') 0, upperArch_mem_Btent _ ht⟩ : BH) =
              lPt (m + 1) s' 0 ⟨le_rfl, zero_le_one⟩ := Subtype.ext (lowerArch_succ_zero m s').symm
          refine ⟨m + 2, ?_⟩
          have hiter (j : ℕ) : ∀ r, (Phi^[j]) (lPt (j + r) s' 0 ⟨le_rfl, zero_le_one⟩) =
              lPt r s' 0 ⟨le_rfl, zero_le_one⟩ := by
            induction j with
            | zero => intro r; simp
            | succ j ih =>
              intro r
              rw [Function.iterate_succ_apply]
              have hstep : Phi (lPt (j + 1 + r) s' 0 ⟨le_rfl, zero_le_one⟩) =
                  lPt (j + r) s' 0 ⟨le_rfl, zero_le_one⟩ := by
                apply Subtype.ext
                simpa [Phi_apply_val, lPt, Nat.add_right_comm] using
                  phiFun_lowerArch_succ (j + r) s' ⟨le_rfl, zero_le_one⟩
              rw [hstep]; exact ih r
          have h1 : (Phi^[m + 1]) (lPt (m + 1) s' 0 ⟨le_rfl, zero_le_one⟩) =
              lPt 0 s' 0 ⟨le_rfl, zero_le_one⟩ := by
            simpa using hiter (m + 1) 0
          rw [heq, show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply', h1]
          simp only [Phi_apply_val, lPt]
          rw [phiFun_lowerArch0 s' ⟨le_rfl, zero_le_one⟩, py_upperArch_pos_iff]
          constructor <;> norm_num
        · have heq : (⟨upperArch (lowerEnd1 m s') 0, upperArch_mem_Btent _ ht⟩ : BH) =
              lPt (m + 1) s' 1 ⟨zero_le_one, le_rfl⟩ := Subtype.ext (lowerArch_succ_one m s').symm
          refine ⟨m + 2, ?_⟩
          have hiter (j : ℕ) : ∀ r, (Phi^[j]) (lPt (j + r) s' 1 ⟨zero_le_one, le_rfl⟩) =
              lPt r s' 1 ⟨zero_le_one, le_rfl⟩ := by
            induction j with
            | zero => intro r; simp
            | succ j ih =>
              intro r
              rw [Function.iterate_succ_apply]
              have hstep : Phi (lPt (j + 1 + r) s' 1 ⟨zero_le_one, le_rfl⟩) =
                  lPt (j + r) s' 1 ⟨zero_le_one, le_rfl⟩ := by
                apply Subtype.ext
                simpa [Phi_apply_val, lPt, Nat.add_right_comm] using
                  phiFun_lowerArch_succ (j + r) s' ⟨zero_le_one, le_rfl⟩
              rw [hstep]; exact ih r
          have h1 : (Phi^[m + 1]) (lPt (m + 1) s' 1 ⟨zero_le_one, le_rfl⟩) =
              lPt 0 s' 1 ⟨zero_le_one, le_rfl⟩ := by
            simpa using hiter (m + 1) 0
          rw [heq, show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply', h1]
          simp only [Phi_apply_val, lPt]
          rw [phiFun_lowerArch0 s' ⟨zero_le_one, le_rfl⟩, py_upperArch_pos_iff]
          constructor <;> norm_num
      · refine ⟨1, ?_⟩
        simp only [Function.iterate_one, Phi_apply_val]
        cases hs : s 0
        · rw [phiFun_upperArch_false hs ht, py_upperArch_pos_iff]; constructor <;> norm_num
        · rw [phiFun_upperArch_true hs ht, py_upperArch_pos_iff]; constructor <;> norm_num
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    refine ⟨k + 1, ?_⟩
    have hiter (j : ℕ) : ∀ r, (Phi^[j]) (lPt (j + r) s t ht) = lPt r s t ht := by
      induction j with
      | zero => intro r; simp
      | succ j ih =>
        intro r
        rw [Function.iterate_succ_apply]
        have hstep : Phi (lPt (j + 1 + r) s t ht) = lPt (j + r) s t ht := by
          apply Subtype.ext
          simpa [Phi_apply_val, lPt, Nat.add_right_comm] using phiFun_lowerArch_succ (j + r) s ht
        rw [hstep]; exact ih r
    have h1 : (Phi^[k]) (lPt k s t ht) = lPt 0 s t ht := by simpa using hiter k 0
    rw [Function.iterate_succ_apply', show (⟨lowerArch k s t, _⟩ : BH) = lPt k s t ht from rfl, h1]
    simp only [Phi_apply_val, lPt]
    rw [phiFun_lowerArch0 s ht, py_upperArch_pos_iff]
    constructor <;> linarith [ht.1, ht.2]

/-- Once `py > 0`, `Phi` preserves `py > 0`. -/
lemma py_pos_Phi_of_py_pos {p : BH} (hp : 0 < py p.1) : 0 < py (Phi p).1 := by
  rcases p with ⟨x, hx⟩
  dsimp only at hp ⊢
  rcases hx with ⟨s, t, ht, rfl⟩ | h
  · have hoo := (py_upperArch_pos_iff s t).mp hp
    simp only [Phi_apply_val]
    cases hs : s 0
    · rw [phiFun_upperArch_false hs ht, py_upperArch_pos_iff]
      exact ⟨by linarith [hoo.1], by linarith [hoo.2]⟩
    · rw [phiFun_upperArch_true hs ht, py_upperArch_pos_iff]
      exact ⟨by linarith [hoo.2], by linarith [hoo.1]⟩
  · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
    linarith [py_lowerArch_nonpos k s ht]

/-! ### 5. Connectedness of `BH` -/

lemma upperStrand_zero_subset_Phi_symm :
    upperStrand (fun _ => false) ⊆ Phi.symm '' upperStrand (fun _ => false) := by
  rintro ⟨x, hx⟩ ⟨t, ht, rfl⟩
  refine ⟨uPt (fun _ => false) (t / 3) ⟨by linarith [ht.1], by linarith [ht.2]⟩,
    ⟨t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩, ?_⟩
  apply Subtype.ext
  simp only [Phi_symm_apply_val, uPt]
  rw [phiInvFun_upperArch_le_third _ ⟨by linarith [ht.1], by linarith [ht.2]⟩]
  have hpsi0 : psi0 (fun _ => false) = fun _ => false := by
    funext n; cases n <;> rfl
  rw [hpsi0]
  congr 1; ring

lemma dense_orbit_upperStrand (s₀ : CantorSeq) :
    Dense (⋃ n : ℕ, (Phi.symm^[n]) '' upperStrand (psi^[n] s₀)) := by
  rw [dense_iff_inter_open]
  intro U hU hUne
  rcases hUne with ⟨p, hpU⟩
  have hex_ne : ∃ q ∈ U, q ≠ originBH := by
    by_cases hp0 : p = originBH
    · subst hp0
      rcases Metric.isOpen_iff.mp hU originBH hpU with ⟨ε, hε, hball⟩
      let t : ℝ := min (1 / 2) (ε / 4)
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, le_trans (min_le_left _ _) (by norm_num)⟩
      have htpos : 0 < t := lt_min (by norm_num) (by linarith)
      refine ⟨uPt (fun _ => false) t ht, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        have hsub : (uPt (fun _ => false) t ht).1 - originBH.1 = pt2 t t := by
          rw [← pt2_eta ((uPt (fun _ => false) t ht).1 - originBH.1)]
          congr 1
          · change px (upperArch (fun _ => false) t) - px (pt2 0 0) = t
            simp [upperArch, cantorVal_zero]
          · change py (upperArch (fun _ => false) t) - py (pt2 0 0) = t
            simp only [upperArch, cantorVal_zero, py_pt2, tentH, sub_zero]
            rw [abs_of_nonpos (by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)])]; ring
        have hnorm : ‖(uPt (fun _ => false) t ht).1 - originBH.1‖ ≤ 2 * t := by
          rw [hsub]; have := norm_pt2_le t t; rw [abs_of_pos htpos] at this; linarith
        linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      · intro heq
        have hpy := congrArg (fun q : BH => py q.1) heq
        have hpos := (py_upperArch_pos_iff (fun _ => false) t).mpr
          ⟨htpos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
        simp [originBH, uPt] at hpy; linarith
    · exact ⟨p, hpU, hp0⟩
  rcases hex_ne with ⟨q, hqU, hq0⟩
  rcases exists_iter_py_pos hq0 with ⟨N, hN⟩
  have hq'U : Phi^[N] q ∈ (Phi^[N]) '' U := ⟨q, hqU, rfl⟩
  have hUopen : IsOpen ((Phi^[N]) '' U) := by
    have heq : (Phi^[N]) '' U = (Phi.symm^[N]) ⁻¹' U := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨Phi.symm^[N] y, hy, by simp⟩
    rw [heq]; exact hU.preimage (Phi.symm.continuous.iterate N)
  have hq'up : ∃ s : CantorSeq, ∃ t ∈ Set.Ioo (0 : ℝ) 1, (Phi^[N] q).1 = upperArch s t := by
    rcases (Phi^[N] q).2 with ⟨s, t, _, heq⟩ | h
    · rw [heq] at hN
      exact ⟨s, t, (py_upperArch_pos_iff s t).mp hN, heq⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, heq⟩
      rw [heq] at hN; linarith [py_lowerArch_nonpos k s ht]
  rcases hq'up with ⟨s, t, ht, hq'eq⟩
  have htIcc : t ∈ Set.Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hpreOpen : IsOpen { u : CantorSeq | uPt u t htIcc ∈ (Phi^[N]) '' U } := by
    have hcont : Continuous (fun u : CantorSeq => uPt u t htIcc) := by
      rw [continuous_induced_rng]
      exact continuous_upperArch.comp (continuous_id.prodMk continuous_const)
    exact hUopen.preimage hcont
  have hsMem : s ∈ { u : CantorSeq | uPt u t htIcc ∈ (Phi^[N]) '' U } := by
    show uPt s t htIcc ∈ (Phi^[N]) '' U
    have : uPt s t htIcc = Phi^[N] q := Subtype.ext hq'eq.symm
    rw [this]; exact hq'U
  rcases exists_cyl_subset_of_isOpen hpreOpen hsMem with ⟨m, hm⟩
  let w := prefixOf s m
  let u := liftWord w (psi^[m + N] s₀)
  have huCyl : u ∈ Cyl w := liftWord_mem_cyl w _
  have huMemU : uPt u t htIcc ∈ (Phi^[N]) '' U := hm huCyl
  rcases huMemU with ⟨z, hzU, hzEq⟩
  refine ⟨z, hzU, Set.mem_iUnion.mpr ⟨m + N, ?_⟩⟩
  have h1 : (Phi^[m]) (uPt u t htIcc) ∈ upperStrand (psi^[m + N] s₀) := by
    refine ⟨iterAngle w t, iterAngle_maps_Icc w htIcc, ?_⟩
    have hiter := Phi_iter_upperArch huCyl htIcc
    rw [psi_iterate_liftWord] at hiter
    simpa [w] using hiter
  rw [← hzEq, ← Function.iterate_add_apply] at h1
  exact ⟨(Phi^[m + N]) z, h1, by simp⟩

lemma isConnected_BH : IsConnected (Set.univ : Set BH) := by
  let A : Set BH := ⋃ n : ℕ, (Phi.symm^[n]) '' upperStrand (fun _ => false)
  have hmono : Monotone (fun n : ℕ => (Phi.symm^[n]) '' upperStrand (fun _ => false)) := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ, Set.image_comp]
    exact Set.image_mono upperStrand_zero_subset_Phi_symm
  have hconn_n (n : ℕ) : IsConnected ((Phi.symm^[n]) '' upperStrand (fun _ => false)) :=
    (isConnected_upperStrand _).image _ (Phi.symm.continuous.iterate n).continuousOn
  have hconnA : IsConnected A := by
    have horig (n : ℕ) : originBH ∈ (Phi.symm^[n]) '' upperStrand (fun _ => false) :=
      hmono (Nat.zero_le n) ⟨originBH,
        ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [originBH, upperArch_zero, cantorVal_zero]⟩, rfl⟩
    refine ⟨⟨originBH, Set.mem_iUnion.mpr ⟨0, horig 0⟩⟩, ?_⟩
    intro u v hu hv hsub ⟨x, hxA, hxu⟩ ⟨y, hyA, hyv⟩
    rcases Set.mem_iUnion.mp hxA with ⟨nx, hnx⟩
    rcases Set.mem_iUnion.mp hyA with ⟨ny, hny⟩
    let N := max nx ny
    have hxN : x ∈ (Phi.symm^[N]) '' upperStrand (fun _ => false) := hmono (le_max_left _ _) hnx
    have hyN : y ∈ (Phi.symm^[N]) '' upperStrand (fun _ => false) := hmono (le_max_right _ _) hny
    rcases (hconn_n N).isPreconnected u v hu hv
        (Set.Subset.trans (Set.subset_iUnion (fun i : ℕ => (Phi.symm^[i]) '' upperStrand (fun _ => false)) N) hsub)
      ⟨x, hxN, hxu⟩ ⟨y, hyN, hyv⟩ with ⟨z, hzN, hzu, hzv⟩
    exact ⟨z, Set.mem_iUnion.mpr ⟨N, hzN⟩, hzu, hzv⟩
  have hdense : Dense A := by
    have hpsi0 (n : ℕ) : (psi^[n]) (fun _ => false) = fun _ => false := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih]; funext k; rfl
    simpa [A, hpsi0] using dense_orbit_upperStrand (fun _ => false)
  rw [← hdense.closure_eq]
  exact hconnA.closure

instance : ConnectedSpace BH := connectedSpace_iff_univ.mpr isConnected_BH

/-! ### 6. Open Side Half-Regions `sideLeft0` and `sideRight0` (shared by Master Theorem and Sections) -/

/-- Left side of `t = a` in `BH` (`0 < a < 1`). -/
def sideLeft0 (a : ℝ) : Set BH :=
  { p | (0 < py p.1 ∧ recoverUpperT p.1 < a) ∨ (py p.1 ≤ 0 ∧ px p.1 ≤ 1 / 3) }

/-- Right side of `t = b` in `BH` (`0 < b < 1`). -/
def sideRight0 (b : ℝ) : Set BH :=
  { p | (0 < py p.1 ∧ b < recoverUpperT p.1) ∨ (py p.1 ≤ 0 ∧ 2 / 3 ≤ px p.1) }

lemma isOpen_sideLeft0 {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) : IsOpen (sideLeft0 a) := by
  rw [← isClosed_compl_iff]
  have hcompl : (sideLeft0 a)ᶜ =
      { p : BH | py p.1 ≤ 0 ∧ 2 / 3 ≤ px p.1 } ∪
      { p : BH | 0 ≤ py p.1 ∧ a ≤ recoverUpperT p.1 } := by
    ext ⟨x, hx⟩
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, sideLeft0, not_or, not_and, not_lt]
    rcases hx with ⟨s, t, ht, rfl⟩ | h
    · have hy := py_upperArch_nonneg s ht
      rw [recoverUpperT_upperArch]
      by_cases hpos : 0 < py (upperArch s t)
      · have hnot : ¬ py (upperArch s t) ≤ 0 := not_le.mpr hpos
        constructor
        · rintro ⟨h1, _⟩; exact Or.inr ⟨hy, h1 hpos⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact (hnot h1).elim
          · exact ⟨fun _ => h2, fun h1 => (hnot h1).elim⟩
      · have hy0 : py (upperArch s t) = 0 := le_antisymm (not_lt.mp hpos) hy
        have ht01 : t = 0 ∨ t = 1 := by
          have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff s]; exact hpos
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · exact Or.inr rfl
            · exact (hnotoo ⟨h1, h2⟩).elim
        rcases ht01 with rfl | rfl
        · have hle : px (upperArch s 0) ≤ 1 / 3 := by
            rw [upperArch_zero, px_pt2]; exact cantorVal_le_one_third s
          constructor
          · rintro ⟨_, h2⟩; linarith [h2 hy0.le]
          · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith [ha.1]
        · have hge : 2 / 3 ≤ px (upperArch s 1) := by
            rw [upperArch_one, px_pt2]; linarith [cantorVal_le_one_third s]
          constructor
          · intro _; exact Or.inl ⟨hy0.le, hge⟩
          · intro _; exact ⟨fun hp => absurd hp hpos, fun _ => by linarith⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
      have hy := py_lowerArch_nonpos k s ht
      have hnotpos : ¬ 0 < py (lowerArch k s t) := not_lt.mpr hy
      cases k with
      | zero =>
        have hge : 2 / 3 ≤ px (lowerArch 0 s t) := by
          rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds s ht).1
        constructor
        · intro _; exact Or.inl ⟨hy, hge⟩
        · intro _; exact ⟨fun hp => absurd hp hnotpos, fun _ => by linarith⟩
      | succ m =>
        have hle : px (lowerArch (m + 1) s t) ≤ 1 / 3 := by
          have hb := (px_lowerArch_bounds (m + 1) s ht).2
          have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le m))
          exact le_trans hb (one_div_le_one_div_of_le (by norm_num) h3)
        constructor
        · rintro ⟨_, h2⟩; linarith [h2 hy]
        · rintro (⟨_, h2⟩ | ⟨hyge, hrt⟩)
          · linarith
          · have hy0 : py (lowerArch (m + 1) s t) = 0 := le_antisymm hy hyge
            have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
              rw [← py_lowerArch_neg_iff (m + 1) s]; linarith
            have ht01 : t = 0 ∨ t = 1 := by
              rcases eq_or_lt_of_le ht.1 with rfl | h1
              · exact Or.inl rfl
              · rcases eq_or_lt_of_le ht.2 with rfl | h2
                · exact Or.inr rfl
                · exact (hnotoo ⟨h1, h2⟩).elim
            rcases ht01 with rfl | rfl
            · rw [lowerArch_succ_zero, recoverUpperT_upperArch] at hrt; linarith [ha.1]
            · rw [lowerArch_succ_one, recoverUpperT_upperArch] at hrt; linarith [ha.1]
  rw [hcompl]
  have hpx : Continuous (fun q : BH => px q.1) := continuous_px.comp continuous_subtype_val
  have hpy : Continuous (fun q : BH => py q.1) := continuous_py.comp continuous_subtype_val
  refine ((isClosed_le hpy continuous_const).inter (isClosed_le continuous_const hpx)).union ?_
  have hsub : Set.MapsTo (Subtype.val : BH → EuclideanSpace ℝ (Fin 2))
      { p : BH | 0 ≤ py p.1 } { x | recoverUpperC x ≤ 1 / 3 } := by
    rintro ⟨x, hx⟩ hy
    dsimp only at hy ⊢
    rcases mem_upperSet_of_nonneg_py hx hy with ⟨s, t, _, rfl⟩
    change recoverUpperC (upperArch s t) ≤ 1 / 3
    rw [recoverUpperC_upperArch]; exact cantorVal_le_one_third s
  have hcl0 : IsClosed { p : BH | 0 ≤ py p.1 } := isClosed_le continuous_const hpy
  have hcontT : ContinuousOn (fun p : BH => recoverUpperT p.1) { p : BH | 0 ≤ py p.1 } :=
    continuousOn_recoverUpperT.comp continuous_subtype_val.continuousOn hsub
  have hpre : IsClosed ((Subtype.val : { p : BH | 0 ≤ py p.1 } → BH) ⁻¹'
      { p : BH | a ≤ recoverUpperT p.1 }) :=
    isClosed_Ici.preimage (continuousOn_iff_continuous_domRestrict.mp hcontT)
  have himg := (hcl0.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hpre
  have heq : { p : BH | 0 ≤ py p.1 ∧ a ≤ recoverUpperT p.1 } =
      Subtype.val '' ((Subtype.val : { p : BH | 0 ≤ py p.1 } → BH) ⁻¹'
        { p : BH | a ≤ recoverUpperT p.1 }) := by
    ext p; simp [and_comm]
  rw [heq]; exact himg

lemma isOpen_sideRight0 {b : ℝ} (hb : b ∈ Set.Ioo (0 : ℝ) 1) : IsOpen (sideRight0 b) := by
  rw [← isClosed_compl_iff]
  have hcompl : (sideRight0 b)ᶜ =
      { p : BH | py p.1 ≤ 0 ∧ px p.1 ≤ 1 / 3 } ∪
      { p : BH | 0 ≤ py p.1 ∧ recoverUpperT p.1 ≤ b } := by
    ext ⟨x, hx⟩
    simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_ofPred_eq, sideRight0, not_or, not_and, not_lt]
    rcases hx with ⟨s, t, ht, rfl⟩ | h
    · have hy := py_upperArch_nonneg s ht
      rw [recoverUpperT_upperArch]
      by_cases hpos : 0 < py (upperArch s t)
      · have hnot : ¬ py (upperArch s t) ≤ 0 := not_le.mpr hpos
        constructor
        · rintro ⟨h1, _⟩; exact Or.inr ⟨hy, h1 hpos⟩
        · rintro (⟨h1, _⟩ | ⟨_, h2⟩)
          · exact (hnot h1).elim
          · exact ⟨fun _ => h2, fun h1 => (hnot h1).elim⟩
      · have hy0 : py (upperArch s t) = 0 := le_antisymm (not_lt.mp hpos) hy
        have ht01 : t = 0 ∨ t = 1 := by
          have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff s]; exact hpos
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · exact Or.inr rfl
            · exact (hnotoo ⟨h1, h2⟩).elim
        rcases ht01 with rfl | rfl
        · have hle : px (upperArch s 0) ≤ 1 / 3 := by
            rw [upperArch_zero, px_pt2]; exact cantorVal_le_one_third s
          constructor
          · intro _; exact Or.inl ⟨hy0.le, hle⟩
          · intro _; exact ⟨fun hp => absurd hp hpos, fun _ => by linarith⟩
        · have hge : 2 / 3 ≤ px (upperArch s 1) := by
            rw [upperArch_one, px_pt2]; linarith [cantorVal_le_one_third s]
          constructor
          · rintro ⟨_, h2⟩; linarith [h2 hy0.le]
          · rintro (⟨_, h2⟩ | ⟨_, h2⟩) <;> linarith [hb.2]
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
      have hy := py_lowerArch_nonpos k s ht
      have hnotpos : ¬ 0 < py (lowerArch k s t) := not_lt.mpr hy
      cases k with
      | zero =>
        have hge : 2 / 3 ≤ px (lowerArch 0 s t) := by
          rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds s ht).1
        constructor
        · rintro ⟨_, h2⟩; linarith [h2 hy]
        · rintro (⟨_, h2⟩ | ⟨hyge, hrt⟩)
          · linarith
          · have hy0 : py (lowerArch 0 s t) = 0 := le_antisymm hy hyge
            have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
              rw [← py_lowerArch_neg_iff 0 s]; linarith
            have ht01 : t = 0 ∨ t = 1 := by
              rcases eq_or_lt_of_le ht.1 with rfl | h1
              · exact Or.inl rfl
              · rcases eq_or_lt_of_le ht.2 with rfl | h2
                · exact Or.inr rfl
                · exact (hnotoo ⟨h1, h2⟩).elim
            rw [lowerArch_zero_eq] at hrt
            rcases ht01 with rfl | rfl
            · rw [lowerArch1_zero, recoverUpperT_upperArch] at hrt; linarith [hb.2]
            · rw [lowerArch1_one, recoverUpperT_upperArch] at hrt; linarith [hb.2]
      | succ m =>
        have hle : px (lowerArch (m + 1) s t) ≤ 1 / 3 := by
          have hb' := (px_lowerArch_bounds (m + 1) s ht).2
          have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
            simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le m))
          exact le_trans hb' (one_div_le_one_div_of_le (by norm_num) h3)
        constructor
        · intro _; exact Or.inl ⟨hy, hle⟩
        · intro _; exact ⟨fun hp => absurd hp hnotpos, fun _ => by linarith⟩
  rw [hcompl]
  have hpx : Continuous (fun q : BH => px q.1) := continuous_px.comp continuous_subtype_val
  have hpy : Continuous (fun q : BH => py q.1) := continuous_py.comp continuous_subtype_val
  refine ((isClosed_le hpy continuous_const).inter (isClosed_le hpx continuous_const)).union ?_
  have hsub : Set.MapsTo (Subtype.val : BH → EuclideanSpace ℝ (Fin 2))
      { p : BH | 0 ≤ py p.1 } { x | recoverUpperC x ≤ 1 / 3 } := by
    rintro ⟨x, hx⟩ hy
    dsimp only at hy ⊢
    rcases mem_upperSet_of_nonneg_py hx hy with ⟨s, t, _, rfl⟩
    change recoverUpperC (upperArch s t) ≤ 1 / 3
    rw [recoverUpperC_upperArch]; exact cantorVal_le_one_third s
  have hcl0 : IsClosed { p : BH | 0 ≤ py p.1 } := isClosed_le continuous_const hpy
  have hcontT : ContinuousOn (fun p : BH => recoverUpperT p.1) { p : BH | 0 ≤ py p.1 } :=
    continuousOn_recoverUpperT.comp continuous_subtype_val.continuousOn hsub
  have hpre : IsClosed ((Subtype.val : { p : BH | 0 ≤ py p.1 } → BH) ⁻¹'
      { p : BH | recoverUpperT p.1 ≤ b }) :=
    isClosed_Iic.preimage (continuousOn_iff_continuous_domRestrict.mp hcontT)
  have himg := (hcl0.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed).mp hpre
  have heq : { p : BH | 0 ≤ py p.1 ∧ recoverUpperT p.1 ≤ b } =
      Subtype.val '' ((Subtype.val : { p : BH | 0 ≤ py p.1 } → BH) ⁻¹'
        { p : BH | recoverUpperT p.1 ≤ b }) := by
    ext p; simp [and_comm]
  rw [heq]; exact himg

/-! ### 7. Master Structure Theorem: Every Proper Subcontinuum Lies Inside `Phi^{-N}(upperStrand s)` -/

/-- Helper: if a connected set `Y` maps into `upperSet` under `Phi^[N]`, it lies in one `upperStrand`. -/
lemma connected_subset_upperStrand_of_all_upper {Y : Set BH} (hYconn : IsConnected Y) (N : ℕ)
    (hPhiUp : ∀ p ∈ Y, ∃ s : CantorSeq, ∃ t ∈ Set.Icc (0 : ℝ) 1, ((Phi^[N]) p).1 = upperArch s t) :
    ∃ s : CantorSeq, (Phi^[N]) '' Y ⊆ upperStrand s := by
  rcases hYconn.nonempty with ⟨p₀, hp₀Y⟩
  rcases hPhiUp p₀ hp₀Y with ⟨s₀, t₀, ht₀, hp₀eq⟩
  refine ⟨s₀, ?_⟩
  rintro _ ⟨p, hpY, rfl⟩
  rcases hPhiUp p hpY with ⟨s, t, ht, hpeq⟩
  have hseq : s = s₀ := by
    by_contra hne
    have hex : ∃ n, s n ≠ s₀ n := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    classical
    let n := Nat.find hex
    have hdiff := Nat.find_spec hex
    let A := cantorVal '' Cyl (prefixOf s (n + 1))
    let B := cantorVal '' (Cyl (prefixOf s (n + 1)))ᶜ
    have hAclosed : IsClosed A :=
      ((isClosed_cyl _).isCompact.image continuous_cantorVal).isClosed
    have hBclosed : IsClosed B :=
      (((isOpen_cyl _).isClosed_compl).isCompact.image continuous_cantorVal).isClosed
    have hABdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro _ ⟨u₁, hu₁, rfl⟩ ⟨u₂, hu₂, heq⟩
      exact hu₂ (cantorVal_injective heq ▸ hu₁)
    let f : BH → ℝ := fun q => recoverUpperC ((Phi^[N]) q).1
    have hfcont : Continuous f :=
      continuous_recoverUpperC.comp (continuous_subtype_val.comp (Phi.continuous.iterate N))
    have hYcov : Y ⊆ f ⁻¹' A ∪ f ⁻¹' B := by
      intro q hqY
      rcases hPhiUp q hqY with ⟨u, tu, _, hqeq⟩
      have hfq : f q = cantorVal u := by simp [f, hqeq, recoverUpperC_upperArch]
      by_cases hu : u ∈ Cyl (prefixOf s (n + 1))
      · left; exact ⟨u, hu, hfq.symm⟩
      · right; exact ⟨u, hu, hfq.symm⟩
    have hdisjPre : Disjoint (f ⁻¹' A) (f ⁻¹' B) := hABdisj.preimage f
    have h1 : (Y ∩ (f ⁻¹' B)ᶜ).Nonempty := ⟨p, hpY, fun h =>
      Set.disjoint_left.mp hdisjPre ⟨s, mem_cyl_prefixOf s (n + 1), by
        simp [f, hpeq, recoverUpperC_upperArch]⟩ h⟩
    have h2 : (Y ∩ (f ⁻¹' A)ᶜ).Nonempty := ⟨p₀, hp₀Y, fun h =>
      Set.disjoint_left.mp hdisjPre h ⟨s₀, fun hmem =>
        hdiff (by
          have := hmem ⟨n, by simp⟩
          rw [prefixOf_getElem] at this
          exact this.symm), by
        simp [f, hp₀eq, recoverUpperC_upperArch]⟩⟩
    rcases hYconn.isPreconnected (f ⁻¹' B)ᶜ (f ⁻¹' A)ᶜ
      (hBclosed.preimage hfcont).isOpen_compl (hAclosed.preimage hfcont).isOpen_compl
      (fun q hq => by
        rcases hYcov hq with hqA | hqB
        · left; exact fun h => Set.disjoint_left.mp hdisjPre hqA h
        · right; exact fun h => Set.disjoint_left.mp hdisjPre h hqB)
      h1 h2 with ⟨q, hqY, hqnotB, hqnotA⟩
    rcases hYcov hqY with hqA | hqB
    · exact hqnotA hqA
    · exact hqnotB hqB
  subst hseq
  exact ⟨t, ht, hpeq⟩

lemma cut_upper_disconnects {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    {Y : Set BH} (hYconn : IsConnected Y)
    (hYmiss : ∀ s : CantorSeq, uPt s θ ⟨hθ.1.le, hθ.2.le⟩ ∉ Y) :
    ∃ (N : ℕ) (s : CantorSeq), (Phi^[N]) '' Y ⊆ upperStrand s := by
  let B_right := sideRight0 θ
  let B_left := sideLeft0 θ
  have hYsub : Y ⊆ B_right ∪ B_left := by
    intro p hpY
    rcases p with ⟨x, hx⟩
    rcases hx with ⟨s, t, ht, rfl⟩ | h
    · by_cases hy : 0 < py (upperArch s t)
      · have hne : t ≠ θ := fun h => hYmiss s (by subst h; exact hpY)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · right; left; exact ⟨hy, by dsimp only; rw [recoverUpperT_upperArch]; exact hlt⟩
        · left; left; exact ⟨hy, by dsimp only; rw [recoverUpperT_upperArch]; exact hgt⟩
      · have hy0 : py (upperArch s t) ≤ 0 := not_lt.mp hy
        have ht01 : t = 0 ∨ t = 1 := by
          have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff s]; exact hy
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · exact Or.inr rfl
            · exact (hnotoo ⟨h1, h2⟩).elim
        rcases ht01 with rfl | rfl
        · right; right; exact ⟨hy0, by dsimp only; rw [upperArch_zero, px_pt2]; exact cantorVal_le_one_third s⟩
        · left; right; exact ⟨hy0, by dsimp only; rw [upperArch_one, px_pt2]; linarith [cantorVal_le_one_third s]⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
      have hy0 := py_lowerArch_nonpos k s ht
      cases k with
      | zero =>
        left; right; exact ⟨hy0, by dsimp only; rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds s ht).1⟩
      | succ k =>
        right; right
        refine ⟨hy0, ?_⟩
        dsimp only
        have hb := (px_lowerArch_bounds (k + 1) s ht).2
        have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le k))
        exact le_trans hb (one_div_le_one_div_of_le (by norm_num) h3)
  have hRightOpen : IsOpen B_right := isOpen_sideRight0 hθ
  have hLeftOpen : IsOpen B_left := isOpen_sideLeft0 hθ
  have hdisj : Disjoint B_right B_left := by
    rw [Set.disjoint_left]
    intro p h1 h2
    rcases h1 with ⟨hy1, ht1⟩ | ⟨hy1, hx1⟩ <;> rcases h2 with ⟨hy2, ht2⟩ | ⟨hy2, hx2⟩ <;> linarith
  rcases isPreconnected_subset_left_or_right hYconn.isPreconnected hRightOpen hLeftOpen hdisj hYsub
    with hYR | hYL
  · -- Case 1: `Y ⊆ B_right`, so `Phi '' Y ⊆ upperSet`!
    have hPhiUp : ∀ p ∈ Y, ∃ s : CantorSeq, ∃ t ∈ Set.Icc (0 : ℝ) 1, ((Phi^[1]) p).1 = upperArch s t := by
      intro p hp
      simp only [Function.iterate_one, Phi_apply_val]
      rcases hYR hp with ⟨hy, _⟩ | ⟨hy, hx⟩
      · rcases p.2 with ⟨s, t, ht, heq⟩ | h
        · rw [heq]
          cases hs : s 0
          · exact ⟨psi s, t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, phiFun_upperArch_false hs ht⟩
          · exact ⟨psi s, 1 - t / 3, ⟨by linarith [ht.2], by linarith [ht.1]⟩, phiFun_upperArch_true hs ht⟩
        · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, heq⟩
          rw [heq] at hy; linarith [py_lowerArch_nonpos k s ht]
      · rcases p.2 with ⟨s, t, ht, heq⟩ | h
        · rw [heq]
          cases hs : s 0
          · exact ⟨psi s, t / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, phiFun_upperArch_false hs ht⟩
          · exact ⟨psi s, 1 - t / 3, ⟨by linarith [ht.2], by linarith [ht.1]⟩, phiFun_upperArch_true hs ht⟩
        · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, heq⟩
          cases k with
          | zero =>
            rw [heq]
            exact ⟨s, (1 + t) / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, phiFun_lowerArch0 s ht⟩
          | succ k =>
            rw [heq] at hx
            have hb := (px_lowerArch_bounds (k + 1) s ht).2
            have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (k + 1) := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le k))
            have hdiv : 1 / (3 : ℝ) ^ (k + 1) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
            linarith
    rcases connected_subset_upperStrand_of_all_upper hYconn 1 hPhiUp with ⟨s₀, hs₀⟩
    exact ⟨1, s₀, hs₀⟩
  · -- Case 2: `Y ⊆ B_left`!
    by_cases hex : ∃ m : ℕ, ∃ p ∈ Y,
        (py p.1 ≤ 0 ∧ 2 / (3 : ℝ) ^ (m + 2) ≤ px p.1 ∧ px p.1 ≤ 1 / (3 : ℝ) ^ (m + 1)) ∨
        (0 < py p.1 ∧ 2 / (3 : ℝ) ^ (m + 2) ≤ recoverUpperC p.1 ∧
          recoverUpperC p.1 ≤ 1 / (3 : ℝ) ^ (m + 1))
    · rcases hex with ⟨m, p₀, hp₀Y, hp₀K⟩
      let Km : Set BH :=
        { p | (py p.1 ≤ 0 ∧ 2 / (3 : ℝ) ^ (m + 2) ≤ px p.1 ∧ px p.1 ≤ 1 / (3 : ℝ) ^ (m + 1)) ∨
              (0 < py p.1 ∧ 2 / (3 : ℝ) ^ (m + 2) ≤ recoverUpperC p.1 ∧
                recoverUpperC p.1 ≤ 1 / (3 : ℝ) ^ (m + 1)) }
      let Outm : Set BH :=
        { p | (py p.1 ≤ 0 ∧ (px p.1 ≤ 1 / (3 : ℝ) ^ (m + 2) ∨ 2 / (3 : ℝ) ^ (m + 1) ≤ px p.1)) ∨
              (0 < py p.1 ∧ (recoverUpperC p.1 ≤ 1 / (3 : ℝ) ^ (m + 2) ∨
                2 / (3 : ℝ) ^ (m + 1) ≤ recoverUpperC p.1)) }
      have hLeftSub : B_left ⊆ Km ∪ Outm := by
        intro ⟨x, hx⟩ hL
        have hcantor (s : CantorSeq) :
            (2 / (3 : ℝ) ^ (m + 2) ≤ cantorVal s ∧ cantorVal s ≤ 1 / (3 : ℝ) ^ (m + 1)) ∨
            (cantorVal s ≤ 1 / (3 : ℝ) ^ (m + 2) ∨ 2 / (3 : ℝ) ^ (m + 1) ≤ cantorVal s) := by
          by_cases hpre : ∃ k < m, s k = true
          · right; right
            rcases hpre with ⟨k, hkm, hsk⟩
            have hle : cantorTerm s k ≤ cantorVal s :=
              (summable_cantorTerm s).le_tsum k (fun j _ => cantorTerm_nonneg s j)
            unfold cantorTerm at hle; rw [hsk] at hle; simp only [↓reduceIte] at hle
            have hpow : (3 : ℝ) ^ (k + 2) ≤ (3 : ℝ) ^ (m + 1) :=
              pow_le_pow_right₀ (by norm_num) (by omega)
            exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow) hle
          · push Not at hpre
            have hall0 : ∀ k < m, s k = false := fun k hk => by
              cases hsk : s k <;> [rfl; exact (hpre k hk hsk).elim]
            have hseq : s = psi0^[m] (fun j => s (m + j)) := by
              funext k
              have hpsi0 (k : ℕ) (v : CantorSeq) (r : ℕ) :
                  (psi0^[k] v) r = if r < k then false else v (r - k) := by
                induction k generalizing r with
                | zero => simp
                | succ q ih =>
                  rw [Function.iterate_succ_apply']
                  cases r with
                  | zero => simp [psi0]
                  | succ r' =>
                    simp only [psi0_succ]; rw [ih r']
                    by_cases hr : r' < q
                    · simp [hr, show r' + 1 < q + 1 by omega]
                    · simp [hr, show ¬ (r' + 1 < q + 1) by omega, show r' + 1 - (q + 1) = r' - q by omega]
              rw [hpsi0 m]
              split_ifs with hk
              · exact hall0 k hk
              · congr 1; omega
            rw [hseq, cantorVal_psi0_iter]
            cases hsm : s m
            · right; left
              have hle : cantorVal (fun j => s (m + j)) ≤ 1 / 9 :=
                cantorVal_le_one_ninth_of_false (by simpa using hsm)
              calc cantorVal (fun j => s (m + j)) / (3 : ℝ) ^ m
                  ≤ (1 / 9) / (3 : ℝ) ^ m := div_le_div_of_nonneg_right hle (by positivity)
                _ = 1 / (3 : ℝ) ^ (m + 2) := by rw [pow_add, pow_two]; ring
            · left
              have hge : 2 / 9 ≤ cantorVal (fun j => s (m + j)) :=
                cantorVal_ge_two_ninths_of_true (by simpa using hsm)
              have hle : cantorVal (fun j => s (m + j)) ≤ 1 / 3 := cantorVal_le_one_third _
              constructor
              · calc 2 / (3 : ℝ) ^ (m + 2) = (2 / 9) / (3 : ℝ) ^ m := by rw [pow_add, pow_two]; ring
                  _ ≤ _ := div_le_div_of_nonneg_right hge (by positivity)
              · calc cantorVal (fun j => s (m + j)) / (3 : ℝ) ^ m
                    ≤ (1 / 3) / (3 : ℝ) ^ m := div_le_div_of_nonneg_right hle (by positivity)
                  _ = 1 / (3 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
        rcases hx with ⟨s, t, ht, rfl⟩ | h
        · by_cases hy : 0 < py (upperArch s t)
          · rcases hcantor s with h1 | h2
            · left; right; dsimp only; rw [recoverUpperC_upperArch]; exact ⟨hy, h1⟩
            · right; right; dsimp only; rw [recoverUpperC_upperArch]; exact ⟨hy, h2⟩
          · have hy0 : py (upperArch s t) ≤ 0 := not_lt.mp hy
            have ht0 : t = 0 := by
              have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff s]; exact hy
              rcases eq_or_lt_of_le ht.1 with rfl | h1
              · rfl
              · rcases eq_or_lt_of_le ht.2 with rfl | h2
                · rcases hL with ⟨hpos, _⟩ | ⟨_, hle⟩
                  · exact (hy hpos).elim
                  · dsimp only at hle; rw [upperArch_one, px_pt2] at hle; linarith [cantorVal_le_one_third s]
                · exact (hnotoo ⟨h1, h2⟩).elim
            subst ht0
            rcases hcantor s with h1 | h2
            · left; left; exact ⟨hy0, by simpa [upperArch_zero] using h1⟩
            · right; left; exact ⟨hy0, by simpa [upperArch_zero] using h2⟩
        · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
          have hy0 := py_lowerArch_nonpos k s ht
          have hb := px_lowerArch_bounds k s ht
          by_cases hkm : k = m + 1
          · subst hkm; left; left; exact ⟨hy0, hb⟩
          · right; left
            refine ⟨hy0, ?_⟩
            dsimp only
            rcases lt_or_gt_of_ne hkm with hlt | hgt
            · right
              have hpow : (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ (m + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              exact le_trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow) hb.1
            · left
              have hpow : (3 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ k :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              exact le_trans hb.2 (one_div_le_one_div_of_le (by positivity) hpow)
      let g : BH → ℝ := fun p => if py p.1 ≤ 0 then px p.1 else recoverUpperC p.1
      have hcontG : ContinuousOn g B_left := by
        rw [continuousOn_iff_continuous_domRestrict]
        have hA : IsClosed { q : B_left | py q.1.1 ≤ 0 } :=
          isClosed_le (continuous_py.comp (continuous_subtype_val.comp continuous_subtype_val)) continuous_const
        have hB : IsClosed { q : B_left | 0 ≤ py q.1.1 } :=
          isClosed_le continuous_const (continuous_py.comp (continuous_subtype_val.comp continuous_subtype_val))
        rw [← continuousOn_univ, ← show ({ q : B_left | py q.1.1 ≤ 0 } ∪ { q : B_left | 0 ≤ py q.1.1 } = Set.univ) by
          ext q; simp [le_total]]
        refine continuousOn_union_of_isClosed hA hB ?_ ?_
        · refine (continuous_px.comp (continuous_subtype_val.comp continuous_subtype_val)).continuousOn.congr ?_
          intro q hq
          have hle : py q.1.1 ≤ 0 := hq
          simp only [Set.domRestrict_apply, g, hle, ↓reduceIte, Function.comp_apply]
        · refine (continuous_recoverUpperC.comp
            (continuous_subtype_val.comp continuous_subtype_val)).continuousOn.congr ?_
          intro q hq
          by_cases hle : py q.1.1 ≤ 0
          · have hy0 : py q.1.1 = 0 := le_antisymm hle hq
            have hxle : px q.1.1 ≤ 1 / 3 := by
              rcases q.2 with ⟨hpos, _⟩ | ⟨_, hx⟩
              · linarith
              · exact hx
            simp only [Set.domRestrict_apply, g, hle, ↓reduceIte, Function.comp_apply, recoverUpperC]
            rw [hy0, sub_zero, abs_of_nonpos (by linarith)]; ring
          · simp only [Set.domRestrict_apply, g, hle, ↓reduceIte, Function.comp_apply]
      have hYKm : Y ⊆ Km := by
        have hconnG : IsConnected (g '' Y) := hYconn.image g (hcontG.mono hYL)
        have hgp0 : g p₀ ∈ Set.Icc (2 / (3 : ℝ) ^ (m + 2)) (1 / (3 : ℝ) ^ (m + 1)) := by
          rcases hp₀K with ⟨hy, h1, h2⟩ | ⟨hy, h1, h2⟩
          · simp only [g, hy, ↓reduceIte]; exact ⟨h1, h2⟩
          · simp only [g, not_le.mpr hy, ↓reduceIte]; exact ⟨h1, h2⟩
        have hpowpos1 : (0 : ℝ) < (3 : ℝ) ^ (m + 1) := by positivity
        have hpowpos2 : (0 : ℝ) < (3 : ℝ) ^ (m + 2) := by positivity
        have h3eq : (3 : ℝ) ^ (m + 2) = 3 * (3 : ℝ) ^ (m + 1) := by rw [pow_succ]; ring
        have h1_lt : 1 / (3 : ℝ) ^ (m + 2) < 3 / (2 * (3 : ℝ) ^ (m + 2)) := by
          rw [div_lt_div_iff₀ hpowpos2 (by positivity)]; linarith
        have h2_lt : 3 / (2 * (3 : ℝ) ^ (m + 2)) < 2 / (3 : ℝ) ^ (m + 2) := by
          rw [div_lt_div_iff₀ (by positivity) hpowpos2]; linarith
        have h3_lt : 1 / (3 : ℝ) ^ (m + 1) < 3 / (2 * (3 : ℝ) ^ (m + 1)) := by
          rw [div_lt_div_iff₀ hpowpos1 (by positivity)]; linarith
        have h4_lt : 3 / (2 * (3 : ℝ) ^ (m + 1)) < 2 / (3 : ℝ) ^ (m + 1) := by
          rw [div_lt_div_iff₀ (by positivity) hpowpos1]; linarith
        have hmid_lt : 2 / (3 : ℝ) ^ (m + 2) < 1 / (3 : ℝ) ^ (m + 1) := by
          rw [h3eq, div_lt_div_iff₀ (by positivity) hpowpos1]; linarith
        have hmiss1 : (3 / (2 * (3 : ℝ) ^ (m + 2))) ∉ g '' Y := by
          rintro ⟨q, hqY, hqeq⟩
          rcases hLeftSub (hYL hqY) with hK | hO
          · rcases hK with ⟨hy, h1, _⟩ | ⟨hy, h1, _⟩
            · simp [g, hy] at hqeq; linarith
            · simp [g, not_le.mpr hy] at hqeq; linarith
          · rcases hO with ⟨hy, h1 | h2⟩ | ⟨hy, h1 | h2⟩
            · simp [g, hy] at hqeq; linarith
            · simp [g, hy] at hqeq; linarith
            · simp [g, not_le.mpr hy] at hqeq; linarith
            · simp [g, not_le.mpr hy] at hqeq; linarith
        have hmiss2 : (3 / (2 * (3 : ℝ) ^ (m + 1))) ∉ g '' Y := by
          rintro ⟨q, hqY, hqeq⟩
          rcases hLeftSub (hYL hqY) with hK | hO
          · rcases hK with ⟨hy, _, h2⟩ | ⟨hy, _, h2⟩
            · simp [g, hy] at hqeq; linarith
            · simp [g, not_le.mpr hy] at hqeq; linarith
          · rcases hO with ⟨hy, h1 | h2⟩ | ⟨hy, h1 | h2⟩
            · simp [g, hy] at hqeq; linarith
            · simp [g, hy] at hqeq; linarith
            · simp [g, not_le.mpr hy] at hqeq; linarith
            · simp [g, not_le.mpr hy] at hqeq; linarith
        intro q hqY
        rcases hLeftSub (hYL hqY) with hK | hO
        · exact hK
        · exfalso
          have hord := hconnG.isPreconnected.ordConnected
          rcases hO with ⟨hy, h1 | h2⟩ | ⟨hy, h1 | h2⟩
          · have hgq : g q ≤ 1 / (3 : ℝ) ^ (m + 2) := by simp only [g, hy, ↓reduceIte]; exact h1
            exact hmiss1 (hord.out ⟨q, hqY, rfl⟩ ⟨p₀, hp₀Y, rfl⟩ ⟨by linarith, by linarith [hgp0.1]⟩)
          · have hgq : 2 / (3 : ℝ) ^ (m + 1) ≤ g q := by simp only [g, hy, ↓reduceIte]; exact h2
            exact hmiss2 (hord.out ⟨p₀, hp₀Y, rfl⟩ ⟨q, hqY, rfl⟩ ⟨by linarith [hgp0.2], by linarith⟩)
          · have hgq : g q ≤ 1 / (3 : ℝ) ^ (m + 2) := by simp only [g, not_le.mpr hy, ↓reduceIte]; exact h1
            exact hmiss1 (hord.out ⟨q, hqY, rfl⟩ ⟨p₀, hp₀Y, rfl⟩ ⟨by linarith, by linarith [hgp0.1]⟩)
          · have hgq : 2 / (3 : ℝ) ^ (m + 1) ≤ g q := by simp only [g, not_le.mpr hy, ↓reduceIte]; exact h2
            exact hmiss2 (hord.out ⟨p₀, hp₀Y, rfl⟩ ⟨q, hqY, rfl⟩ ⟨by linarith [hgp0.2], by linarith⟩)
      have hPhiUp : ∀ p ∈ Y, ∃ s : CantorSeq, ∃ t ∈ Set.Icc (0 : ℝ) 1,
          ((Phi^[m + 2]) p).1 = upperArch s t := by
        intro p hpY
        have hpK := hYKm hpY
        rcases p with ⟨x, hx⟩
        rcases hx with ⟨s, t, ht, rfl⟩ | h
        · have hiter (N : ℕ) : ∀ u t', (ht' : t' ∈ Set.Icc (0 : ℝ) 1) →
              ∃ v t'', t'' ∈ Set.Icc (0 : ℝ) 1 ∧ ((Phi^[N]) (uPt u t' ht')).1 = upperArch v t'' := by
            induction N with
            | zero => intro u t' ht'; exact ⟨u, t', ht', rfl⟩
            | succ N ih =>
              intro u t' ht'
              rw [Function.iterate_succ_apply]
              cases hu : u 0
              · have hstep : Phi (uPt u t' ht') =
                    uPt (psi u) (t' / 3) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩ :=
                  Subtype.ext (by simpa [Phi_apply_val, uPt] using phiFun_upperArch_false hu ht')
                rw [hstep]; exact ih _ _ _
              · have hstep : Phi (uPt u t' ht') =
                    uPt (psi u) (1 - t' / 3) ⟨by linarith [ht'.2], by linarith [ht'.1]⟩ :=
                  Subtype.ext (by simpa [Phi_apply_val, uPt] using phiFun_upperArch_true hu ht')
                rw [hstep]; exact ih _ _ _
          exact hiter (m + 2) s t ht
        · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
          have hkm : k = m + 1 := by
            have hy := py_lowerArch_nonpos k s ht
            have hb := px_lowerArch_bounds k s ht
            have hxK : 2 / (3 : ℝ) ^ (m + 2) ≤ px (lowerArch k s t) ∧
                px (lowerArch k s t) ≤ 1 / (3 : ℝ) ^ (m + 1) := by
              rcases hpK with ⟨_, h1, h2⟩ | ⟨hpos, _⟩
              · exact ⟨h1, h2⟩
              · dsimp only at hpos; linarith
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hpow : (3 : ℝ) ^ (k + 1) ≤ (3 : ℝ) ^ (m + 1) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hdiv : 2 / (3 : ℝ) ^ (m + 1) ≤ 2 / (3 : ℝ) ^ (k + 1) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
              have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (m + 1) := by positivity
              have h2eq : 2 / (3 : ℝ) ^ (m + 1) = 1 / (3 : ℝ) ^ (m + 1) + 1 / (3 : ℝ) ^ (m + 1) := by ring
              linarith [hb.1, hxK.2]
            · have hpow : (3 : ℝ) ^ (m + 2) ≤ (3 : ℝ) ^ k :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have hdiv : 1 / (3 : ℝ) ^ k ≤ 1 / (3 : ℝ) ^ (m + 2) :=
                one_div_le_one_div_of_le (by positivity) hpow
              have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (m + 2) := by positivity
              have h2eq : 2 / (3 : ℝ) ^ (m + 2) = 1 / (3 : ℝ) ^ (m + 2) + 1 / (3 : ℝ) ^ (m + 2) := by ring
              linarith [hb.2, hxK.1]
          subst hkm
          have hiter (j : ℕ) : ∀ r, (Phi^[j]) (lPt (j + r) s t ht) = lPt r s t ht := by
            induction j with
            | zero => intro r; simp
            | succ j ih =>
              intro r
              rw [Function.iterate_succ_apply]
              have hstep : Phi (lPt (j + 1 + r) s t ht) = lPt (j + r) s t ht :=
                Subtype.ext (by simpa [Phi_apply_val, lPt, Nat.add_right_comm] using
                  phiFun_lowerArch_succ (j + r) s ht)
              rw [hstep]; exact ih r
          have h1 : (Phi^[m + 1]) (lPt (m + 1) s t ht) = lPt 0 s t ht := by simpa using hiter (m + 1) 0
          refine ⟨s, (1 + t) / 3, ⟨by linarith [ht.1], by linarith [ht.2]⟩, ?_⟩
          rw [show m + 2 = (m + 1) + 1 by omega, Function.iterate_succ_apply',
            show (⟨lowerArch (m + 1) s t, _⟩ : BH) = lPt (m + 1) s t ht from rfl, h1]
          simpa [Phi_apply_val, lPt] using phiFun_lowerArch0 s ht
      rcases connected_subset_upperStrand_of_all_upper hYconn (m + 2) hPhiUp with ⟨s₀, hs₀⟩
      exact ⟨m + 2, s₀, hs₀⟩
    · -- Case 2b: `Y` hits NO band `K_m`, so `Y ⊆ upperStrand (fun _ => false)` (`N = 0`)!
      push Not at hex
      refine ⟨0, fun _ => false, ?_⟩
      rintro _ ⟨⟨x, hx⟩, hpY, rfl⟩
      simp only [Function.iterate_zero, id_eq]
      rcases hx with ⟨s, t, ht, rfl⟩ | h
      · have hs0 : s = fun _ => false := by
          by_contra hne
          rcases eq_lowerEnd_of_ne_zero hne with ⟨m, s', rfl | rfl⟩
          · have hbounds : 2 / (3 : ℝ) ^ (m + 2) ≤ cantorVal (lowerEnd0 m s') ∧
                cantorVal (lowerEnd0 m s') ≤ 1 / (3 : ℝ) ^ (m + 1) := by
              rw [cantorVal_lowerEnd0]
              have h0 := cantorVal_nonneg s'
              have h1 := cantorVal_le_one_third s'
              constructor
              · rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (m + 1)]
              · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            rcases hYL hpY with ⟨hy, _⟩ | ⟨hy, _⟩
            · dsimp only at hy
              have := (hex m _ hpY).2 hy (by dsimp only; rw [recoverUpperC_upperArch]; exact hbounds.1)
              dsimp only at this; rw [recoverUpperC_upperArch] at this; linarith [hbounds.2]
            · dsimp only at hy
              have ht0 : t = 0 := by
                have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff]; linarith
                rcases eq_or_lt_of_le ht.1 with rfl | h1
                · rfl
                · rcases eq_or_lt_of_le ht.2 with rfl | h2
                  · rcases hYL hpY with ⟨hpos, _⟩ | ⟨_, hle⟩
                    · dsimp only at hpos; linarith
                    · dsimp only at hle; rw [upperArch_one, px_pt2] at hle
                      linarith [cantorVal_le_one_third (lowerEnd0 m s')]
                  · exact (hnotoo ⟨h1, h2⟩).elim
              subst ht0
              have := (hex m _ hpY).1 hy (by simpa [upperArch_zero] using hbounds.1)
              dsimp only at this; rw [upperArch_zero, px_pt2] at this; linarith [hbounds.2]
          · have hbounds : 2 / (3 : ℝ) ^ (m + 2) ≤ cantorVal (lowerEnd1 m s') ∧
                cantorVal (lowerEnd1 m s') ≤ 1 / (3 : ℝ) ^ (m + 1) := by
              rw [cantorVal_lowerEnd1]
              have h0 := cantorVal_nonneg s'
              have h1 := cantorVal_le_one_third s'
              constructor
              · rw [pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith [pow_pos (by norm_num : (0 : ℝ) < 3) (m + 1)]
              · exact div_le_div_of_nonneg_right (by linarith) (by positivity)
            rcases hYL hpY with ⟨hy, _⟩ | ⟨hy, _⟩
            · dsimp only at hy
              have := (hex m _ hpY).2 hy (by dsimp only; rw [recoverUpperC_upperArch]; exact hbounds.1)
              dsimp only at this; rw [recoverUpperC_upperArch] at this; linarith [hbounds.2]
            · dsimp only at hy
              have ht0 : t = 0 := by
                have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff]; linarith
                rcases eq_or_lt_of_le ht.1 with rfl | h1
                · rfl
                · rcases eq_or_lt_of_le ht.2 with rfl | h2
                  · rcases hYL hpY with ⟨hpos, _⟩ | ⟨_, hle⟩
                    · dsimp only at hpos; linarith
                    · dsimp only at hle; rw [upperArch_one, px_pt2] at hle
                      linarith [cantorVal_le_one_third (lowerEnd1 m s')]
                  · exact (hnotoo ⟨h1, h2⟩).elim
              subst ht0
              have := (hex m _ hpY).1 hy (by simpa [upperArch_zero] using hbounds.1)
              dsimp only at this; rw [upperArch_zero, px_pt2] at this; linarith [hbounds.2]
        subst hs0
        exact ⟨t, ht, rfl⟩
      · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
        exfalso
        cases k with
        | zero =>
          rcases hYL hpY with ⟨hy, _⟩ | ⟨_, hx⟩
          · dsimp only at hy; linarith [py_lowerArch_nonpos 0 s ht]
          · dsimp only at hx; rw [lowerArch_zero_eq] at hx; linarith [(px_lowerArch1_bounds s ht).1]
        | succ m =>
          have hb := px_lowerArch_bounds (m + 1) s ht
          have := (hex m _ hpY).1 (py_lowerArch_nonpos (m + 1) s ht) hb.1
          dsimp only at this; linarith [hb.2]

/-- **Master Structure Theorem for `BH`**: every proper closed connected subset `X ⊂neq Set.univ`
satisfies `∃ N s, (Phi^[N]) '' X ⊆ upperStrand s`. -/
theorem proper_subcontinuum_subset_upperStrand {X : Set BH}
    (hXclosed : IsClosed X) (hXconn : IsConnected X) (hXne : X ≠ Set.univ) :
    ∃ (N : ℕ) (s : CantorSeq), (Phi^[N]) '' X ⊆ upperStrand s := by
  have hOopen : IsOpen Xᶜ := hXclosed.isOpen_compl
  have hOne : Xᶜ.Nonempty := Set.nonempty_compl.mpr hXne
  rcases hOne with ⟨p, hp⟩
  have hexq : ∃ q ∈ Xᶜ, q ≠ originBH := by
    by_cases hp0 : p = originBH
    · subst hp0
      rcases Metric.isOpen_iff.mp hOopen originBH hp with ⟨ε, hε, hball⟩
      let t : ℝ := min (1 / 2) (ε / 4)
      have ht : t ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, le_trans (min_le_left _ _) (by norm_num)⟩
      have htpos : 0 < t := lt_min (by norm_num) (by linarith)
      refine ⟨uPt (fun _ => false) t ht, hball ?_, ?_⟩
      · rw [Metric.mem_ball, Subtype.dist_eq, dist_eq_norm]
        have hsub : (uPt (fun _ => false) t ht).1 - originBH.1 = pt2 t t := by
          rw [← pt2_eta ((uPt (fun _ => false) t ht).1 - originBH.1)]
          congr 1
          · change px (upperArch (fun _ => false) t) - px (pt2 0 0) = t
            simp [upperArch, cantorVal_zero]
          · change py (upperArch (fun _ => false) t) - py (pt2 0 0) = t
            simp only [upperArch, cantorVal_zero, py_pt2, tentH, sub_zero]
            rw [abs_of_nonpos (by linarith [min_le_left (1 / 2 : ℝ) (ε / 4)])]; ring
        have hnorm : ‖(uPt (fun _ => false) t ht).1 - originBH.1‖ ≤ 2 * t := by
          rw [hsub]; have := norm_pt2_le t t; rw [abs_of_pos htpos] at this; linarith
        linarith [min_le_right (1 / 2 : ℝ) (ε / 4)]
      · intro heq
        have hpy := congrArg (fun r : BH => py r.1) heq
        have hpos := (py_upperArch_pos_iff (fun _ => false) t).mpr
          ⟨htpos, lt_of_le_of_lt (min_le_left _ _) (by norm_num)⟩
        simp [originBH, uPt] at hpy; linarith
    · exact ⟨p, hp, hp0⟩
  rcases hexq with ⟨q, hq, hq0⟩
  rcases exists_iter_py_pos hq0 with ⟨M, hM⟩
  have hO'open : IsOpen ((Phi^[M]) '' Xᶜ) := by
    have heq : (Phi^[M]) '' Xᶜ = (Phi.symm^[M]) ⁻¹' Xᶜ := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨Phi.symm^[M] y, hy, by simp⟩
    rw [heq]; exact hOopen.preimage (Phi.symm.continuous.iterate M)
  have hq'up : ∃ s₀ : CantorSeq, ∃ θ₀ ∈ Set.Ioo (0 : ℝ) 1, (Phi^[M] q).1 = upperArch s₀ θ₀ := by
    rcases (Phi^[M] q).2 with ⟨s₀, θ₀, _, heq⟩ | h
    · rw [heq] at hM; exact ⟨s₀, θ₀, (py_upperArch_pos_iff s₀ θ₀).mp hM, heq⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s₀, θ₀, ht₀, heq⟩
      rw [heq] at hM; linarith [py_lowerArch_nonpos k s₀ ht₀]
  rcases hq'up with ⟨s₀, θ₀, hθ₀, hq'eq⟩
  have hθ₀Icc : θ₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ₀.1.le, hθ₀.2.le⟩
  have hpreOpen : IsOpen { u : CantorSeq | uPt u θ₀ hθ₀Icc ∈ (Phi^[M]) '' Xᶜ } := by
    have hcont : Continuous (fun u : CantorSeq => uPt u θ₀ hθ₀Icc) := by
      rw [continuous_induced_rng]
      exact continuous_upperArch.comp (continuous_id.prodMk continuous_const)
    exact hO'open.preimage hcont
  have hs₀Mem : s₀ ∈ { u : CantorSeq | uPt u θ₀ hθ₀Icc ∈ (Phi^[M]) '' Xᶜ } := by
    show uPt s₀ θ₀ hθ₀Icc ∈ (Phi^[M]) '' Xᶜ
    rw [show uPt s₀ θ₀ hθ₀Icc = Phi^[M] q from Subtype.ext hq'eq.symm]
    exact ⟨q, hq, rfl⟩
  rcases exists_cyl_subset_of_isOpen hpreOpen hs₀Mem with ⟨r, hr⟩
  let w := prefixOf s₀ r
  let θ := iterAngle w θ₀
  have hθ : θ ∈ Set.Ioo (0 : ℝ) 1 := iterAngle_maps_Ioo w hθ₀
  let Y : Set BH := (Phi^[M + r]) '' X
  have hYconn : IsConnected Y := hXconn.image _ (Phi.continuous.iterate (M + r)).continuousOn
  have hYmiss : ∀ u : CantorSeq, uPt u θ ⟨hθ.1.le, hθ.2.le⟩ ∉ Y := by
    intro u huY
    rcases huY with ⟨x, hxX, hxeq⟩
    let v := liftWord w u
    have hvCyl : v ∈ Cyl w := liftWord_mem_cyl w u
    have hvCompl : uPt v θ₀ hθ₀Icc ∈ (Phi^[M]) '' Xᶜ := hr hvCyl
    have hiter : (Phi^[r]) (uPt v θ₀ hθ₀Icc) = uPt u θ ⟨hθ.1.le, hθ.2.le⟩ := by
      apply Subtype.ext
      have h1 := Phi_iter_upperArch hvCyl hθ₀Icc
      rw [psi_iterate_liftWord] at h1
      simpa [w, θ, uPt] using h1
    rcases hvCompl with ⟨y, hyCompl, hyeq⟩
    have hxy : (Phi^[M + r]) y = (Phi^[M + r]) x := by
      rw [show M + r = r + M by omega, Function.iterate_add_apply, hyeq, hiter, ← hxeq]
      rw [show r + M = M + r by omega]
    have hyx : y = x := (Phi.bijective.iterate (M + r)).1 hxy
    exact hyCompl (hyx ▸ hxX)
  rcases cut_upper_disconnects hθ hYconn hYmiss with ⟨K, s, hKs⟩
  refine ⟨K + (M + r), s, ?_⟩
  rw [Function.iterate_add, Set.image_comp]
  exact hKs

/-! ### 8. Indecomposability and Exact Characterization of Composants of `BH` -/

/-- `BH` is indecomposable: it is not the union of two proper closed connected subsets. -/
theorem BH_indecomposable {X₁ X₂ : Set BH}
    (h1c : IsClosed X₁) (h1conn : IsConnected X₁) (h1ne : X₁ ≠ Set.univ)
    (h2c : IsClosed X₂) (h2conn : IsConnected X₂) (h2ne : X₂ ≠ Set.univ) :
    X₁ ∪ X₂ ≠ Set.univ := by
  rcases proper_subcontinuum_subset_upperStrand h1c h1conn h1ne with ⟨N₁, s₁, hs₁⟩
  rcases proper_subcontinuum_subset_upperStrand h2c h2conn h2ne with ⟨N₂, s₂, hs₂⟩
  let N := max N₁ N₂
  have hlift (k : ℕ) (s : CantorSeq) (Y : Set BH) (hY : Y ⊆ upperStrand s) :
      (Phi^[k]) '' Y ⊆ upperStrand (psi^[k] s) := by
    induction k generalizing s Y with
    | zero => simpa using hY
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ', Set.image_comp]
      exact (Set.image_mono (ih s Y hY)).trans (Phi_image_upperStrand_subset _)
  have h1N : (Phi^[N]) '' X₁ ⊆ upperStrand (psi^[N - N₁] s₁) := by
    have heq : (Phi^[N]) '' X₁ = (Phi^[N - N₁]) '' ((Phi^[N₁]) '' X₁) := by
      rw [← Set.image_comp, ← Function.iterate_add, Nat.sub_add_cancel (le_max_left N₁ N₂)]
    rw [heq]; exact hlift (N - N₁) s₁ _ hs₁
  have h2N : (Phi^[N]) '' X₂ ⊆ upperStrand (psi^[N - N₂] s₂) := by
    have heq : (Phi^[N]) '' X₂ = (Phi^[N - N₂]) '' ((Phi^[N₂]) '' X₂) := by
      rw [← Set.image_comp, ← Function.iterate_add, Nat.sub_add_cancel (le_max_right N₁ N₂)]
    rw [heq]; exact hlift (N - N₂) s₂ _ hs₂
  intro huniv
  have h3 : ∃ s₃ : CantorSeq, s₃ ≠ psi^[N - N₁] s₁ ∧ s₃ ≠ psi^[N - N₂] s₂ := by
    refine ⟨fun n => if n = 0 then !((psi^[N - N₁] s₁) 0) else !((psi^[N - N₂] s₂) n), ?_, ?_⟩
    · intro h; have h0 := congrFun h 0; simp at h0
    · intro h; have h1 := congrFun h 1; simp at h1
  rcases h3 with ⟨s₃, hne1, hne2⟩
  let q := uPt s₃ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hqMem : q ∈ (Phi^[N]) '' (X₁ ∪ X₂) := by
    rw [huniv]
    exact ⟨(Phi.symm^[N]) q, trivial, by simp⟩
  rw [Set.image_union] at hqMem
  rcases hqMem with hq1 | hq2
  · rcases h1N hq1 with ⟨t, _, heq⟩
    exact hne1 (upperArch_injective heq).1
  · rcases h2N hq2 with ⟨t, _, heq⟩
    exact hne2 (upperArch_injective heq).1

/-- The composant `composant p` of a point `p : BH`. -/
def composant (p : BH) : Set BH :=
  { q | ∃ K : Set BH, IsClosed K ∧ IsConnected K ∧ K ≠ Set.univ ∧ p ∈ K ∧ q ∈ K }

/-- Exact algebraic characterization of `composant p` via `Phi^[N]` and `upperStrand`. -/
lemma mem_composant_iff {p q : BH} :
    q ∈ composant p ↔ ∃ (N : ℕ) (s : CantorSeq),
      (Phi^[N] p) ∈ upperStrand s ∧ (Phi^[N] q) ∈ upperStrand s := by
  constructor
  · rintro ⟨K, hKc, hKconn, hKne, hpK, hqK⟩
    rcases proper_subcontinuum_subset_upperStrand hKc hKconn hKne with ⟨N, s, hNs⟩
    exact ⟨N, s, hNs ⟨p, hpK, rfl⟩, hNs ⟨q, hqK, rfl⟩⟩
  · rintro ⟨N, s, hp, hq⟩
    let K := (Phi.symm^[N]) '' upperStrand s
    refine ⟨K, ?_, ?_, ?_, ?_, ?_⟩
    · exact ((isCompact_upperStrand s).image (Phi.symm.continuous.iterate N)).isClosed
    · exact (isConnected_upperStrand s).image _ (Phi.symm.continuous.iterate N).continuousOn
    · intro huniv
      have hsup : upperStrand s = Set.univ := by
        have h := congrArg (fun S => (Phi^[N]) '' S) huniv
        have h1 : (Phi^[N]) '' K = upperStrand s := by
          ext x; constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; simpa using hz
          · intro hx; exact ⟨(Phi.symm^[N]) x, ⟨x, hx, rfl⟩, by simp⟩
        have h2 : (Phi^[N]) '' (Set.univ : Set BH) = Set.univ :=
          Set.image_univ_of_surjective (Phi.surjective.iterate N)
        rw [h1, h2] at h; exact h
      let s' : CantorSeq := fun n => !(s n)
      have hne : s' ≠ s := fun h => by
        have h0 := congrFun h 0
        cases hs0 : s 0 <;> simp [s', hs0] at h0
      have hmem : uPt s' (1 / 2) ⟨by norm_num, by norm_num⟩ ∈ upperStrand s := by
        rw [hsup]; trivial
      rcases hmem with ⟨t, _, heq⟩
      exact hne (upperArch_injective heq).1
    · exact ⟨Phi^[N] p, hp, by simp⟩
    · exact ⟨Phi^[N] q, hq, by simp⟩

lemma mem_composant_self (p : BH) : p ∈ composant p := by
  refine ⟨{p}, isClosed_singleton, isConnected_singleton, ?_, rfl, rfl⟩
  intro h
  have h1 : originBH = p := Set.mem_singleton_iff.mp (h ▸ Set.mem_univ originBH)
  have h2 : uPt (fun _ => true) (1 / 2) ⟨by norm_num, by norm_num⟩ = p :=
    Set.mem_singleton_iff.mp (h ▸ Set.mem_univ _)
  have heq : originBH = uPt (fun _ => true) (1 / 2) ⟨by norm_num, by norm_num⟩ := h1.trans h2.symm
  have hpy := congrArg (fun r : BH => py r.1) heq
  have hpos := (py_upperArch_pos_iff (fun _ => true) (1 / 2)).mpr ⟨by norm_num, by norm_num⟩
  simp [originBH, uPt] at hpy; linarith

lemma composant_symm {p q : BH} (h : q ∈ composant p) : p ∈ composant q := by
  rcases mem_composant_iff.mp h with ⟨N, s, hp, hq⟩
  exact mem_composant_iff.mpr ⟨N, s, hq, hp⟩

lemma composant_trans {p q r : BH} (hpq : q ∈ composant p) (hqr : r ∈ composant q) :
    r ∈ composant p := by
  rcases hpq with ⟨K₁, h1c, h1conn, h1ne, hp1, hq1⟩
  rcases hqr with ⟨K₂, h2c, h2conn, h2ne, hq2, hr2⟩
  refine ⟨K₁ ∪ K₂, h1c.union h2c, ?_, BH_indecomposable h1c h1conn h1ne h2c h2conn h2ne,
    Or.inl hp1, Or.inr hr2⟩
  exact h1conn.union ⟨q, hq1, hq2⟩ h2conn

lemma composant_eq_of_mem {p q : BH} (h : q ∈ composant p) : composant q = composant p := by
  ext r
  exact ⟨fun hr => composant_trans h hr, fun hr => composant_trans (composant_symm h) hr⟩

/-- Every point `p : BH` eventually lands on some `upperStrand s` under `Phi^[N]`. -/
lemma exists_Phi_iter_mem_upperStrand (p : BH) :
    ∃ (N : ℕ) (s : CantorSeq), (Phi^[N] p) ∈ upperStrand s := by
  by_cases hp0 : p = originBH
  · subst hp0
    exact ⟨0, fun _ => false, 0, ⟨le_rfl, zero_le_one⟩, by simp [originBH, upperArch, cantorVal_zero]⟩
  · rcases exists_iter_py_pos hp0 with ⟨N, hN⟩
    rcases (Phi^[N] p).2 with ⟨s, t, ht, heq⟩ | h
    · exact ⟨N, s, t, ht, heq⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, heq⟩
      rw [heq] at hN; linarith [py_lowerArch_nonpos k s ht]

/-- Every composant is dense in `BH`. -/
lemma dense_composant (p : BH) : Dense (composant p) := by
  rcases exists_Phi_iter_mem_upperStrand p with ⟨N₀, s₀, hp₀⟩
  have hsub : (Phi.symm^[N₀]) '' (⋃ n : ℕ, (Phi.symm^[n]) '' upperStrand (psi^[n] s₀)) ⊆
      composant p := by
    rintro _ ⟨_, hmem, rfl⟩
    rcases Set.mem_iUnion.mp hmem with ⟨n, y, hy, rfl⟩
    rw [mem_composant_iff]
    refine ⟨n + N₀, psi^[n] s₀, ?_, ?_⟩
    · rw [Function.iterate_add_apply]
      have hlift (k : ℕ) : ∀ u q, q ∈ upperStrand u → (Phi^[k] q) ∈ upperStrand (psi^[k] u) := by
        induction k with
        | zero => intro u q hq; exact hq
        | succ k ih =>
          intro u q hq
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
          exact Phi_image_upperStrand_subset _ ⟨Phi^[k] q, ih u q hq, rfl⟩
      exact hlift n s₀ _ hp₀
    · rw [Function.iterate_add_apply, Phi_iter_apply_symm_iter, Phi_iter_apply_symm_iter]
      exact hy
  have hdense : Dense ((Phi.symm^[N₀]) '' (⋃ n : ℕ, (Phi.symm^[n]) '' upperStrand (psi^[n] s₀))) := by
    rw [dense_iff_inter_open]
    intro U hU ⟨y, hyU⟩
    have hpre : IsOpen ((Phi.symm^[N₀]) ⁻¹' U) := hU.preimage (Phi.symm.continuous.iterate N₀)
    rcases dense_iff_inter_open.mp (dense_orbit_upperStrand s₀) _ hpre
      ⟨Phi^[N₀] y, by simpa using hyU⟩ with ⟨z, hzU, hzOrb⟩
    exact ⟨Phi.symm^[N₀] z, hzU, z, hzOrb, rfl⟩
  exact hdense.mono hsub

lemma upperStrand_subset_composant_of_inter {p : BH} {s : CantorSeq}
    (h : (upperStrand s ∩ composant p).Nonempty) : upperStrand s ⊆ composant p := by
  rcases h with ⟨q, hqs, hqp⟩
  intro r hrs
  have hrq : r ∈ composant q := mem_composant_iff.mpr ⟨0, s, hqs, hrs⟩
  exact composant_trans hqp hrq

lemma countable_strands_meeting_composant (p : BH) :
    { s : CantorSeq | (upperStrand s ∩ composant p).Nonempty }.Countable := by
  rcases exists_Phi_iter_mem_upperStrand p with ⟨N₀, s₀, hp₀⟩
  have hsub : { s : CantorSeq | (upperStrand s ∩ composant p).Nonempty } ⊆
      ⋃ N : ℕ, { s : CantorSeq | psi^[N + N₀] s = psi^[N] s₀ } := by
    intro s ⟨q, hqs, hqp⟩
    rcases mem_composant_iff.mp hqp with ⟨M, u, hpM, hqM⟩
    let N := max M N₀ - N₀
    have hMN : M ≤ N + N₀ := by omega
    have hlift (k : ℕ) : ∀ v r, r ∈ upperStrand v → (Phi^[k] r) ∈ upperStrand (psi^[k] v) := by
      induction k with
      | zero => intro v r hr; exact hr
      | succ k ih =>
        intro v r hr
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact Phi_image_upperStrand_subset _ ⟨Phi^[k] r, ih v r hr, rfl⟩
    have hp1 : (Phi^[N + N₀] p) ∈ upperStrand (psi^[N] s₀) := by
      rw [Function.iterate_add_apply]
      exact hlift N s₀ _ hp₀
    have hp2 : (Phi^[N + N₀] p) ∈ upperStrand (psi^[N + N₀ - M] u) := by
      have h := hlift (N + N₀ - M) u _ hpM
      rwa [← Function.iterate_add_apply, show N + N₀ - M + M = N + N₀ by omega] at h
    have hq1 : (Phi^[N + N₀] q) ∈ upperStrand (psi^[N + N₀] s) := hlift (N + N₀) s q hqs
    have hq2 : (Phi^[N + N₀] q) ∈ upperStrand (psi^[N + N₀ - M] u) := by
      have h := hlift (N + N₀ - M) u _ hqM
      rwa [← Function.iterate_add_apply, show N + N₀ - M + M = N + N₀ by omega] at h
    have huniq {v₁ v₂ : CantorSeq} {r : BH} (h1 : r ∈ upperStrand v₁) (h2 : r ∈ upperStrand v₂) :
        v₁ = v₂ := by
      rcases h1 with ⟨t₁, _, e₁⟩; rcases h2 with ⟨t₂, _, e₂⟩
      exact (upperArch_injective (e₁.symm.trans e₂)).1
    exact Set.mem_iUnion.mpr ⟨N, (huniq hq1 hq2).trans (huniq hp2 hp1)⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun N => ?_)
  have hfin (k : ℕ) (target : CantorSeq) : { s : CantorSeq | psi^[k] s = target }.Finite := by
    have hsubf : { s : CantorSeq | psi^[k] s = target } ⊆
        (fun w : Fin k → Bool => liftWord (List.ofFn w) target) '' Set.univ := by
      intro s hs
      refine ⟨fun i => s i.1, trivial, ?_⟩
      let w := List.ofFn (fun i : Fin k => s i.1)
      have hlen : w.length = k := List.length_ofFn
      have h1 : psi^[k] (liftWord w target) = target := by
        simpa [hlen] using psi_iterate_liftWord w target
      have h2 : liftWord w target ∈ Cyl w := liftWord_mem_cyl w target
      have hget (i : ℕ) (hi : i < k) : liftWord w target i = s i := by
        have h := h2 ⟨i, by rw [hlen]; exact hi⟩
        simpa [w, List.getElem_ofFn] using h
      funext n
      cases k with
      | zero =>
        simp only [Function.iterate_zero, id_eq] at hs h1
        exact congrFun (h1.trans hs.symm) n
      | succ d =>
        by_cases hn : n < d + 1
        · exact hget n hn
        · have hn' : n = d + 1 + (n - (d + 1)) := by omega
          rw [hn']
          have e1 := congrFun h1 (n - (d + 1))
          have e2 := congrFun hs (n - (d + 1))
          rw [psi_iterate_succ] at e1 e2
          rw [hget d (by omega)] at e1
          have heq := e1.trans e2.symm
          change liftWord w target (d + 1 + (n - (d + 1))) = s (d + 1 + (n - (d + 1)))
          generalize liftWord w target (d + 1 + (n - (d + 1))) = a at heq ⊢
          generalize s d = b at heq
          generalize s (d + 1 + (n - (d + 1))) = c at heq ⊢
          cases a <;> cases b <;> cases c <;> simp at heq ⊢
    exact (Set.finite_univ.image _).subset hsubf
  exact (hfin (N + N₀) (psi^[N] s₀)).countable

end Erdos910
