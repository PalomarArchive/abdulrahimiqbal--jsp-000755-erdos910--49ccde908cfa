module

public import Mathlib

/-!
# Cantor Space Parameterization and Symbolic Dynamics for Rudin's Construction

This module sets up the Cantor space `CantorSeq := ℕ → Bool`, its embedding `cantorVal` onto
$\mathcal{C} \cap [0, 1/3]$, the folded shift map `psi` (modeling the Knaster buckethandle
stretching-and-folding map on upper strands), basic clopen cylinders `Cyl w`, affine angle maps
`iterAngle w`, and the maximal-prefix tree partition lemma on `List Bool`.
-/

@[expose] public section

namespace Erdos910

/-- Binary Cantor space `ℕ → Bool`. -/
abbrev CantorSeq := ℕ → Bool

/-- `n`-th ternary term of `cantorVal s`: either `0` or `2 / 3^(n + 2)`. -/
noncomputable def cantorTerm (s : CantorSeq) (n : ℕ) : ℝ :=
  if s n then 2 / (3 : ℝ) ^ (n + 2) else 0

/-- Embedding of `ℕ → Bool` onto $\mathcal{C} \cap [0, 1/3]$. -/
noncomputable def cantorVal (s : CantorSeq) : ℝ :=
  ∑' n, cantorTerm s n

lemma summable_two_div_three_pow :
    Summable (fun n : ℕ => (2 : ℝ) / (3 : ℝ) ^ (n + 2)) := by
  have h : Summable (fun n : ℕ => ((1 / 3 : ℝ) ^ n)) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  have h2 := h.mul_left (2 / 9 : ℝ)
  refine h2.congr fun n => ?_
  rw [pow_add, pow_two, one_div, inv_pow]
  ring

lemma tsum_two_div_three_pow :
    (∑' n : ℕ, (2 : ℝ) / (3 : ℝ) ^ (n + 2)) = 1 / 3 := by
  have h : (∑' n : ℕ, (2 : ℝ) / (3 : ℝ) ^ (n + 2)) =
      (2 / 9 : ℝ) * ∑' n : ℕ, (1 / 3 : ℝ) ^ n := by
    rw [← tsum_mul_left]
    congr 1; ext n; rw [pow_add, pow_two, one_div, inv_pow]; ring
  rw [h, tsum_geometric_of_lt_one (by positivity) (by norm_num)]
  norm_num

lemma tsum_two_div_three_pow_shift (m : ℕ) :
    (∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + m + 2)) = 1 / (3 : ℝ) ^ (m + 1) := by
  have h : (∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + m + 2)) =
      (1 / (3 : ℝ) ^ m) * ∑' k : ℕ, (2 : ℝ) / (3 : ℝ) ^ (k + 2) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    rw [show k + m + 2 = (k + 2) + m by omega, pow_add]
    ring
  rw [h, tsum_two_div_three_pow, pow_succ]
  ring

lemma cantorTerm_nonneg (s : CantorSeq) (n : ℕ) : 0 ≤ cantorTerm s n := by
  unfold cantorTerm; split_ifs <;> positivity

lemma cantorTerm_le (s : CantorSeq) (n : ℕ) :
    cantorTerm s n ≤ (2 : ℝ) / (3 : ℝ) ^ (n + 2) := by
  unfold cantorTerm; split_ifs <;> [rfl; positivity]

lemma summable_cantorTerm (s : CantorSeq) : Summable (cantorTerm s) :=
  Summable.of_nonneg_of_le (cantorTerm_nonneg s) (cantorTerm_le s) summable_two_div_three_pow

lemma cantorVal_nonneg (s : CantorSeq) : 0 ≤ cantorVal s :=
  tsum_nonneg (cantorTerm_nonneg s)

lemma cantorVal_le_one_third (s : CantorSeq) : cantorVal s ≤ 1 / 3 := by
  rw [← tsum_two_div_three_pow]
  exact (summable_cantorTerm s).tsum_le_tsum (cantorTerm_le s) summable_two_div_three_pow

lemma cantorVal_zero : cantorVal (fun _ => false) = 0 := by
  simp [cantorVal, cantorTerm]

lemma cantorVal_one : cantorVal (fun _ => true) = 1 / 3 := by
  simpa [cantorVal, cantorTerm] using tsum_two_div_three_pow

lemma cantorVal_succ_eq (s : CantorSeq) :
    cantorVal s = (if s 0 then (2 : ℝ) / 9 else 0) + cantorVal (fun n => s (n + 1)) / 3 := by
  unfold cantorVal
  rw [(summable_cantorTerm s).tsum_eq_zero_add]
  have h0 : cantorTerm s 0 = if s 0 then (2 : ℝ) / 9 else 0 := by
    unfold cantorTerm; norm_num
  rw [h0]
  congr 1
  rw [← tsum_div_const]
  congr 1; ext n
  unfold cantorTerm
  split_ifs
  · rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ]; ring
  · simp

lemma cantorVal_not (s : CantorSeq) :
    cantorVal (fun n => !(s n)) = 1 / 3 - cantorVal s := by
  have hsum : cantorVal (fun n => !(s n)) + cantorVal s = 1 / 3 := by
    unfold cantorVal
    rw [← (summable_cantorTerm _).tsum_add (summable_cantorTerm s), ← tsum_two_div_three_pow]
    congr 1; ext n
    cases h : s n <;> simp [cantorTerm, h]
  linarith

lemma cantorVal_le_one_ninth_of_false {s : CantorSeq} (hs : s 0 = false) :
    cantorVal s ≤ 1 / 9 := by
  rw [cantorVal_succ_eq, hs]
  have h := cantorVal_le_one_third (fun n => s (n + 1))
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
  linarith

lemma cantorVal_ge_two_ninths_of_true {s : CantorSeq} (hs : s 0 = true) :
    2 / 9 ≤ cantorVal s := by
  rw [cantorVal_succ_eq, hs]
  have h := cantorVal_nonneg (fun n => s (n + 1))
  simp only [↓reduceIte]
  linarith

lemma cantorVal_zero_iff {s : CantorSeq} : cantorVal s = 0 ↔ s = fun _ => false := by
  constructor
  · intro h
    funext n
    by_contra hne
    have htrue : s n = true := by cases hsn : s n <;> simp_all
    have hle : cantorTerm s n ≤ cantorVal s :=
      (summable_cantorTerm s).le_tsum n (fun k _ => cantorTerm_nonneg s k)
    have hpos : (0 : ℝ) < cantorTerm s n := by
      unfold cantorTerm; rw [htrue]; simp only [↓reduceIte]; positivity
    linarith
  · rintro rfl; exact cantorVal_zero

lemma cantorVal_strict_sep {s t : CantorSeq} {n : ℕ}
    (hagree : ∀ k < n, s k = t k) (hs : s n = false) (ht : t n = true) :
    cantorVal s + 1 / (3 : ℝ) ^ (n + 2) ≤ cantorVal t := by
  have hsplit (u : CantorSeq) :
      cantorVal u = (∑ k ∈ Finset.range n, cantorTerm u k) +
        cantorTerm u n + ∑' k, cantorTerm u (k + (n + 1)) := by
    unfold cantorVal
    rw [← (summable_cantorTerm u).sum_add_tsum_nat_add (n + 1), Finset.sum_range_succ]
  rw [hsplit s, hsplit t]
  have hpre : ∑ k ∈ Finset.range n, cantorTerm s k = ∑ k ∈ Finset.range n, cantorTerm t k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    unfold cantorTerm
    rw [hagree k (Finset.mem_range.mp hk)]
  have hsn : cantorTerm s n = 0 := by unfold cantorTerm; simp [hs]
  have htn : cantorTerm t n = 2 / (3 : ℝ) ^ (n + 2) := by unfold cantorTerm; simp [ht]
  have htail_t : 0 ≤ ∑' k, cantorTerm t (k + (n + 1)) :=
    tsum_nonneg fun k => cantorTerm_nonneg t _
  have htail_s : ∑' k, cantorTerm s (k + (n + 1)) ≤ 1 / (3 : ℝ) ^ (n + 2) := by
    have hsum_shift : Summable (fun k : ℕ => (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 2)) := by
      simpa [Nat.add_assoc] using
        (summable_nat_add_iff (n + 1)).2 summable_two_div_three_pow
    have hsum_s : Summable (fun k : ℕ => cantorTerm s (k + (n + 1))) :=
      (summable_nat_add_iff (n + 1)).2 (summable_cantorTerm s)
    calc ∑' k, cantorTerm s (k + (n + 1))
        ≤ ∑' k, (2 : ℝ) / (3 : ℝ) ^ (k + (n + 1) + 2) :=
          hsum_s.tsum_le_tsum (fun k => cantorTerm_le s _) hsum_shift
      _ = 1 / (3 : ℝ) ^ (n + 2) := by
          simpa [Nat.add_assoc] using tsum_two_div_three_pow_shift (n + 1)
  rw [hpre, hsn, htn]
  have h2 : (2 : ℝ) / (3 : ℝ) ^ (n + 2) = 1 / (3 : ℝ) ^ (n + 2) + 1 / (3 : ℝ) ^ (n + 2) := by ring
  linarith

lemma cantorVal_injective : Function.Injective cantorVal := by
  intro s t hst
  by_contra hne
  have hex : ∃ n, s n ≠ t n := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  classical
  let n := Nat.find hex
  have hdiff : s n ≠ t n := Nat.find_spec hex
  have hagree : ∀ k < n, s k = t k := fun k hk => by
    by_contra h; exact Nat.find_min hex hk h
  have hpos : (0 : ℝ) < 1 / (3 : ℝ) ^ (n + 2) := by positivity
  cases hsn : s n <;> cases htn : t n
  · exact hdiff (hsn.trans htn.symm)
  · have := cantorVal_strict_sep hagree hsn htn; linarith
  · have := cantorVal_strict_sep (fun k hk => (hagree k hk).symm) htn hsn; linarith
  · exact hdiff (hsn.trans htn.symm)

lemma continuous_cantorVal : Continuous cantorVal := by
  refine continuous_tsum (fun n => ?_) summable_two_div_three_pow (fun n s => ?_)
  · exact (continuous_of_discreteTopology
      (f := fun b : Bool => if b then (2 : ℝ) / (3 : ℝ) ^ (n + 2) else 0)).comp
      (continuous_apply n)
  · rw [Real.norm_of_nonneg (cantorTerm_nonneg s n)]
    exact cantorTerm_le s n

/-- The folded shift map on `CantorSeq`: `psi s n = xor (s 0) (s (n + 1))`. -/
def psi (s : CantorSeq) : CantorSeq :=
  fun n => xor (s 0) (s (n + 1))

/-- Left inverse branch of `psi` (`s 0 = false`, `cantorVal ∈ [0, 1/9]`). -/
def psi0 (s : CantorSeq) : CantorSeq :=
  fun n => match n with
    | 0 => false
    | k + 1 => s k

/-- Right inverse branch of `psi` (`s 0 = true`, `cantorVal ∈ [2/9, 1/3]`). -/
def psi1 (s : CantorSeq) : CantorSeq :=
  fun n => match n with
    | 0 => true
    | k + 1 => !(s k)

@[simp] lemma psi0_zero (s : CantorSeq) : psi0 s 0 = false := rfl
@[simp] lemma psi0_succ (s : CantorSeq) (n : ℕ) : psi0 s (n + 1) = s n := rfl
@[simp] lemma psi1_zero (s : CantorSeq) : psi1 s 0 = true := rfl
@[simp] lemma psi1_succ (s : CantorSeq) (n : ℕ) : psi1 s (n + 1) = !(s n) := rfl

@[simp] lemma psi_psi0 (s : CantorSeq) : psi (psi0 s) = s := by
  funext n; simp [psi, psi0]

@[simp] lemma psi_psi1 (s : CantorSeq) : psi (psi1 s) = s := by
  funext n; simp [psi, psi1]

lemma psi0_psi {s : CantorSeq} (hs : s 0 = false) : psi0 (psi s) = s := by
  funext n; cases n with
  | zero => exact hs.symm
  | succ k => simp [psi, psi0, hs]

lemma psi1_psi {s : CantorSeq} (hs : s 0 = true) : psi1 (psi s) = s := by
  funext n; cases n with
  | zero => exact hs.symm
  | succ k => simp [psi, psi1, hs]

lemma cantorVal_psi0 (s : CantorSeq) : cantorVal (psi0 s) = cantorVal s / 3 := by
  rw [cantorVal_succ_eq]
  simp [psi0]

lemma cantorVal_psi0_iter (k : ℕ) (s : CantorSeq) :
    cantorVal (psi0^[k] s) = cantorVal s / (3 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', cantorVal_psi0, ih, pow_succ]
    ring

lemma cantorVal_psi1 (s : CantorSeq) : cantorVal (psi1 s) = 1 / 3 - cantorVal s / 3 := by
  rw [cantorVal_succ_eq]
  simp only [psi1_zero, ↓reduceIte, psi1_succ]
  rw [cantorVal_not]
  ring

lemma cantorVal_psi_of_false {s : CantorSeq} (hs : s 0 = false) :
    cantorVal (psi s) = 3 * cantorVal s := by
  have h := cantorVal_psi0 (psi s)
  rw [psi0_psi hs] at h
  linarith

lemma cantorVal_psi_of_true {s : CantorSeq} (hs : s 0 = true) :
    cantorVal (psi s) = 1 - 3 * cantorVal s := by
  have h := cantorVal_psi1 (psi s)
  rw [psi1_psi hs] at h
  linarith

lemma continuous_psi : Continuous psi := by
  refine continuous_pi fun n => ?_
  have hf : Continuous (fun p : Bool × Bool => xor p.1 p.2) := continuous_of_discreteTopology
  have hg : Continuous (fun s : CantorSeq => (s 0, s (n + 1))) :=
    (continuous_apply 0).prodMk (continuous_apply (n + 1))
  exact hf.comp hg

lemma continuous_psi0 : Continuous psi0 := by
  refine continuous_pi fun n => ?_
  cases n with
  | zero => exact continuous_const
  | succ k => exact continuous_apply k

lemma continuous_psi1 : Continuous psi1 := by
  refine continuous_pi fun n => ?_
  cases n with
  | zero => exact continuous_const
  | succ k =>
    have hf : Continuous (fun b : Bool => !b) := continuous_of_discreteTopology
    exact hf.comp (continuous_apply k)

/-- Explicit formula for `psi^[d]` for `d ≥ 1`. -/
lemma psi_iterate_succ (d : ℕ) (s : CantorSeq) (n : ℕ) :
    (psi^[d + 1] s) n = xor (s d) (s (d + 1 + n)) := by
  induction d generalizing s n with
  | zero => simp [psi, Nat.add_comm]
  | succ d ih =>
    rw [Function.iterate_succ_apply', psi, ih, ih]
    have h1 : d + 1 + 0 = d + 1 := by omega
    have h2 : d + 1 + (n + 1) = d + 1 + 1 + n := by omega
    rw [h1, h2]
    cases s d <;> cases s (d + 1) <;> cases s (d + 1 + 1 + n) <;> rfl

/-- Basic clopen cylinder determined by a finite prefix `w : List Bool`. -/
def Cyl (w : List Bool) : Set CantorSeq :=
  { s | ∀ i : Fin w.length, s i.1 = w[i.1]'i.2 }

@[simp] lemma cyl_nil : Cyl [] = Set.univ := by
  ext s; simp [Cyl]

lemma mem_cyl_iff {w : List Bool} {s : CantorSeq} :
    s ∈ Cyl w ↔ ∀ i : Fin w.length, s i.1 = w[i.1]'i.2 := Iff.rfl

lemma mem_cyl_cons_iff {b : Bool} {w : List Bool} {s : CantorSeq} :
    s ∈ Cyl (b :: w) ↔ s 0 = b ∧ (fun n => s (n + 1)) ∈ Cyl w := by
  constructor
  · intro h
    refine ⟨h ⟨0, by simp⟩, fun i => ?_⟩
    simpa using h ⟨i.1 + 1, by simp [i.2]⟩
  · rintro ⟨h0, hw⟩ ⟨i, hi⟩
    cases i with
    | zero => simpa using h0
    | succ k => simpa using hw ⟨k, by simpa using hi⟩

lemma mem_cyl_append_iff {u v : List Bool} {s : CantorSeq} :
    s ∈ Cyl (u ++ v) ↔ s ∈ Cyl u ∧ (fun n => s (u.length + n)) ∈ Cyl v := by
  induction u generalizing s with
  | nil => simp [Cyl]
  | cons b u ih =>
    simp only [List.cons_append, List.length_cons, mem_cyl_cons_iff, ih]
    constructor
    · rintro ⟨h0, hu, hv⟩
      refine ⟨⟨h0, hu⟩, fun i => ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv i
    · rintro ⟨⟨h0, hu⟩, hv⟩
      refine ⟨h0, hu, fun i => ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hv i

lemma cyl_append_subset (u v : List Bool) : Cyl (u ++ v) ⊆ Cyl u :=
  fun _ h => (mem_cyl_append_iff.mp h).1

lemma isClopen_cyl (w : List Bool) : IsClopen (Cyl w) := by
  have heq : Cyl w = ⋂ i : Fin w.length, (fun s : CantorSeq => s i.1) ⁻¹' {w[i.1]'i.2} := by
    ext s; simp [Cyl]
  rw [heq]
  exact isClopen_iInter_of_finite fun i =>
    (isClopen_discrete {w[i.1]'i.2}).preimage (continuous_apply i.1)

lemma isOpen_cyl (w : List Bool) : IsOpen (Cyl w) := (isClopen_cyl w).isOpen
lemma isClosed_cyl (w : List Bool) : IsClosed (Cyl w) := (isClopen_cyl w).isClosed

/-- Extend a finite binary word `w` with a tail sequence `t`. -/
def prependWord (w : List Bool) (t : CantorSeq) : CantorSeq :=
  fun n => if h : n < w.length then w[n]'h else t (n - w.length)

lemma prependWord_mem_cyl (w : List Bool) (t : CantorSeq) :
    prependWord w t ∈ Cyl w := by
  intro i
  simp [prependWord, i.2]

lemma cyl_nonempty (w : List Bool) : (Cyl w).Nonempty :=
  ⟨prependWord w (fun _ => false), prependWord_mem_cyl w _⟩

lemma cyl_split (w : List Bool) :
    Cyl w = Cyl (w ++ [false]) ∪ Cyl (w ++ [true]) := by
  ext s
  simp only [Set.mem_union, mem_cyl_append_iff]
  constructor
  · intro hw
    cases h : s w.length
    · left; refine ⟨hw, fun i => ?_⟩
      simp [h]
    · right; refine ⟨hw, fun i => ?_⟩
      simp [h]
  · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw

lemma cyl_split_disjoint (w : List Bool) :
    Disjoint (Cyl (w ++ [false])) (Cyl (w ++ [true])) := by
  rw [Set.disjoint_left]
  intro s h1 h2
  have e1 := (mem_cyl_append_iff.mp h1).2 ⟨0, by simp⟩
  have e2 := (mem_cyl_append_iff.mp h2).2 ⟨0, by simp⟩
  simp at e1 e2
  exact Bool.false_ne_true (e1.symm.trans e2)

/-- Extract the prefix of length `n` of a Cantor sequence `s`. -/
def prefixOf (s : CantorSeq) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => s i.1)

@[simp] lemma prefixOf_length (s : CantorSeq) (n : ℕ) : (prefixOf s n).length = n := by
  simp [prefixOf]

lemma prefixOf_getElem (s : CantorSeq) (n : ℕ) (i : ℕ) (hi : i < (prefixOf s n).length) :
    (prefixOf s n)[i]'hi = s i := by
  simp [prefixOf]

lemma mem_cyl_prefixOf (s : CantorSeq) (n : ℕ) : s ∈ Cyl (prefixOf s n) := by
  intro i
  rw [prefixOf_getElem]

lemma mem_cyl_iff_prefixOf {w : List Bool} {s : CantorSeq} :
    s ∈ Cyl w ↔ prefixOf s w.length = w := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i h1 h2
    rw [prefixOf_getElem]
    exact h ⟨i, h2⟩
  · intro h i
    have hget : (prefixOf s w.length)[i.1]'(by simp [i.2]) = w[i.1]'i.2 := by
      simp [h]
    rwa [prefixOf_getElem] at hget

lemma cyl_subset_iff_prefix {u v : List Bool} :
    Cyl v ⊆ Cyl u ↔ u <+: v := by
  constructor
  · intro hsub
    have hmem : prependWord v (fun _ => false) ∈ Cyl u := hsub (prependWord_mem_cyl v _)
    have hlen : u.length ≤ v.length := by
      by_contra hlt
      push Not at hlt
      have h1 := hsub (prependWord_mem_cyl v (fun _ => false)) ⟨v.length, hlt⟩
      have h2 := hsub (prependWord_mem_cyl v (fun _ => true)) ⟨v.length, hlt⟩
      simp [prependWord] at h1 h2
      exact Bool.false_ne_true (h1.symm.trans h2)
    refine ⟨v.drop u.length, ?_⟩
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      by_cases hi : i < u.length
      · rw [List.getElem_append_left hi]
        have := hmem ⟨i, hi⟩
        have hiv : i < v.length := lt_of_lt_of_le hi hlen
        simpa [prependWord, hiv] using this.symm
      · rw [List.getElem_append_right (by omega)]
        simp [Nat.add_sub_of_le (by omega : u.length ≤ i)]
  · rintro ⟨r, rfl⟩
    exact cyl_append_subset u r

lemma cyl_dichotomy (u v : List Bool) :
    Disjoint (Cyl u) (Cyl v) ∨ Cyl u ⊆ Cyl v ∨ Cyl v ⊆ Cyl u := by
  by_cases h : (Cyl u ∩ Cyl v).Nonempty
  · rcases h with ⟨s, hu, hv⟩
    rcases le_total u.length v.length with hle | hle
    · right; right
      rw [cyl_subset_iff_prefix]
      refine ⟨v.drop u.length, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      by_cases hi : i < u.length
      · rw [List.getElem_append_left hi]
        have e1 := hu ⟨i, hi⟩
        have e2 := hv ⟨i, lt_of_lt_of_le hi hle⟩
        exact e1.symm.trans e2
      · rw [List.getElem_append_right (by omega)]
        simp [Nat.add_sub_of_le (by omega : u.length ≤ i)]
    · right; left
      rw [cyl_subset_iff_prefix]
      refine ⟨u.drop v.length, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      by_cases hi : i < v.length
      · rw [List.getElem_append_left hi]
        have e1 := hv ⟨i, hi⟩
        have e2 := hu ⟨i, lt_of_lt_of_le hi hle⟩
        exact e1.symm.trans e2
      · rw [List.getElem_append_right (by omega)]
        simp [Nat.add_sub_of_le (by omega : v.length ≤ i)]
  · left
    exact Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp h)

lemma exists_cyl_subset_of_isOpen {U : Set CantorSeq} {s : CantorSeq}
    (hU : IsOpen U) (hs : s ∈ U) : ∃ n : ℕ, Cyl (prefixOf s n) ⊆ U := by
  rw [isOpen_pi_iff] at hU
  rcases hU s hs with ⟨I, u, hu, hsub⟩
  let N := (I.sup id) + 1
  refine ⟨N, fun t ht => hsub ?_⟩
  intro i hi
  have hiN : i < N := by
    have : i ≤ I.sup id := Finset.le_sup (f := id) hi
    omega
  have heq : t i = s i := by
    have h1 := ht ⟨i, by rw [prefixOf_length]; exact hiN⟩
    rwa [prefixOf_getElem] at h1
  rw [heq]
  exact (hu i hi).2

/-- Flipped word `w` according to a Boolean flag `b`. -/
def flipWord (b : Bool) (w : List Bool) : List Bool :=
  w.map (xor b)

@[simp] lemma flipWord_false (w : List Bool) : flipWord false w = w := by
  unfold flipWord
  have h : (xor false : Bool → Bool) = id := by funext x; simp
  rw [h, List.map_id]

@[simp] lemma flipWord_true (w : List Bool) : flipWord true w = w.map (!·) := by
  unfold flipWord
  congr 1; funext x; simp

@[simp] lemma flipWord_length (b : Bool) (w : List Bool) : (flipWord b w).length = w.length := by
  simp [flipWord]

lemma mem_cyl_cons_psi {b : Bool} {w : List Bool} {s : CantorSeq} :
    s ∈ Cyl (b :: w) ↔ s 0 = b ∧ psi s ∈ Cyl (flipWord b w) := by
  rw [mem_cyl_cons_iff]
  constructor
  · rintro ⟨h0, hw⟩
    refine ⟨h0, fun i => ?_⟩
    have hi : i.1 < w.length := by simpa [flipWord] using i.2
    have hget : (flipWord b w)[i.1]'i.2 = xor b (w[i.1]'hi) := by
      simp [flipWord]
    have hw' : s (i.1 + 1) = w[i.1]'hi := hw ⟨i.1, hi⟩
    rw [hget, psi, h0, hw']
  · rintro ⟨h0, hw⟩
    refine ⟨h0, fun i => ?_⟩
    have hi : i.1 < (flipWord b w).length := by simp [i.2]
    have h := hw ⟨i.1, hi⟩
    have hget : (flipWord b w)[i.1]'hi = xor b (w[i.1]'i.2) := by
      simp [flipWord]
    rw [hget, psi, h0] at h
    cases b <;> cases h1 : s (i.1 + 1) <;> cases h2 : w[i.1]'i.2 <;> simp_all

lemma psi_mem_cyl_of_cons_false {w : List Bool} {s : CantorSeq} (h : s ∈ Cyl (false :: w)) :
    psi s ∈ Cyl w := by
  have := (mem_cyl_cons_psi.mp h).2
  rwa [flipWord_false] at this

lemma psi_mem_cyl_of_cons_true {w : List Bool} {s : CantorSeq} (h : s ∈ Cyl (true :: w)) :
    psi s ∈ Cyl (w.map (!·)) := by
  have := (mem_cyl_cons_psi.mp h).2
  rwa [flipWord_true] at this

lemma psi_iterate_mem_cyl_iff {u v : List Bool} {s : CantorSeq} (hu : s ∈ Cyl u) :
    psi^[u.length] s ∈ Cyl v ↔
      s ∈ Cyl (u ++ match u.getLast? with | none => v | some b => flipWord b v) := by
  cases hlast : u.getLast? with
  | none =>
    have hu0 : u = [] := List.getLast?_eq_none_iff.mp hlast
    subst hu0; simp
  | some b =>
    have hne : u ≠ [] := fun h => by simp [h] at hlast
    have hlen : 0 < u.length := List.length_pos_of_ne_nil hne
    obtain ⟨d, hd⟩ : ∃ d, u.length = d + 1 := ⟨u.length - 1, by omega⟩
    have hbd : u[d]'(by omega) = b := by
      have h1 : u.getLast? = u[u.length - 1]? := List.getLast?_eq_getElem?
      rw [hlast, hd] at h1
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega : d < u.length),
        Option.some.injEq] at h1
      exact h1.symm
    have hsd : s d = b := by
      have := hu ⟨d, by omega⟩
      simpa [hbd] using this
    rw [mem_cyl_append_iff]
    simp only [hu, true_and, hd]
    constructor
    · intro hv i
      dsimp only
      have hi : i.1 < v.length := by simpa [flipWord] using i.2
      have hpsi : xor (s d) (s (d + 1 + i.1)) = v[i.1]'hi := by
        simpa [psi_iterate_succ] using hv ⟨i.1, hi⟩
      rw [hsd] at hpsi
      have hget : (flipWord b v)[i.1]'i.2 = xor b (v[i.1]'hi) := by simp [flipWord]
      rw [hget, ← hpsi]
      cases b <;> cases s (d + 1 + i.1) <;> rfl
    · intro hv i
      rw [psi_iterate_succ, hsd]
      have hi : i.1 < (flipWord b v).length := by simp [i.2]
      have h : s (d + 1 + i.1) = (flipWord b v)[i.1]'hi := hv ⟨i.1, hi⟩
      have hget : (flipWord b v)[i.1]'hi = xor b (v[i.1]'i.2) := by simp [flipWord]
      rw [hget] at h
      rw [h]
      cases b <;> cases v[i.1]'i.2 <;> rfl

/-- Given a finite prefix `u` and a target sequence `t`, construct the unique `s ∈ Cyl u`
with `psi^[u.length] s = t`. -/
def liftWord (u : List Bool) (t : CantorSeq) : CantorSeq :=
  prependWord u (match u.getLast? with | none => t | some b => fun n => xor b (t n))

lemma liftWord_mem_cyl (u : List Bool) (t : CantorSeq) : liftWord u t ∈ Cyl u :=
  prependWord_mem_cyl u _

lemma psi_iterate_liftWord (u : List Bool) (t : CantorSeq) :
    psi^[u.length] (liftWord u t) = t := by
  cases hlast : u.getLast? with
  | none =>
    have hu0 : u = [] := List.getLast?_eq_none_iff.mp hlast
    subst hu0
    funext n; simp [liftWord, prependWord]
  | some b =>
    have hne : u ≠ [] := fun h => by simp [h] at hlast
    have hlen : 0 < u.length := List.length_pos_of_ne_nil hne
    obtain ⟨d, hd⟩ : ∃ d, u.length = d + 1 := ⟨u.length - 1, by omega⟩
    have hbd : u[d]'(by omega) = b := by
      have h1 : u.getLast? = u[u.length - 1]? := List.getLast?_eq_getElem?
      rw [hlast, hd] at h1
      simp only [Nat.add_sub_cancel, List.getElem?_eq_getElem (by omega : d < u.length),
        Option.some.injEq] at h1
      exact h1.symm
    funext n
    rw [hd, psi_iterate_succ]
    have hs1 : liftWord u t d = b := by
      simp [liftWord, prependWord, hd, hbd]
    have hs2 : liftWord u t (d + 1 + n) = xor b (t n) := by
      unfold liftWord prependWord
      simp [hlast, hd]
      intro h; omega
    rw [hs1, hs2]
    cases b <;> cases t n <;> rfl

/-- Rational affine angle transformation induced by `Φ^[w.length]` on `Cyl w`. -/
def iterAngleQ (w : List Bool) (t : ℚ) : ℚ :=
  match w with
  | [] => t
  | false :: w' => iterAngleQ w' (t / 3)
  | true :: w' => iterAngleQ (w'.map (!·)) (1 - t / 3)
termination_by w.length

/-- Real affine angle transformation induced by `Φ^[w.length]` on `Cyl w`. -/
noncomputable def iterAngle (w : List Bool) (t : ℝ) : ℝ :=
  match w with
  | [] => t
  | false :: w' => iterAngle w' (t / 3)
  | true :: w' => iterAngle (w'.map (!·)) (1 - t / 3)
termination_by w.length

@[simp] lemma iterAngleQ_nil (t : ℚ) : iterAngleQ [] t = t := by simp [iterAngleQ]
@[simp] lemma iterAngleQ_cons_false (w : List Bool) (t : ℚ) :
    iterAngleQ (false :: w) t = iterAngleQ w (t / 3) := by simp [iterAngleQ]
@[simp] lemma iterAngleQ_cons_true (w : List Bool) (t : ℚ) :
    iterAngleQ (true :: w) t = iterAngleQ (w.map (!·)) (1 - t / 3) := by simp [iterAngleQ]

@[simp] lemma iterAngle_nil (t : ℝ) : iterAngle [] t = t := by simp [iterAngle]
@[simp] lemma iterAngle_cons_false (w : List Bool) (t : ℝ) :
    iterAngle (false :: w) t = iterAngle w (t / 3) := by simp [iterAngle]
@[simp] lemma iterAngle_cons_true (w : List Bool) (t : ℝ) :
    iterAngle (true :: w) t = iterAngle (w.map (!·)) (1 - t / 3) := by simp [iterAngle]

lemma iterAngle_cast (w : List Bool) (q : ℚ) :
    iterAngle w (q : ℝ) = (iterAngleQ w q : ℝ) := by
  induction n : w.length generalizing w q with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero n
    subst hw; simp
  | succ k ih =>
    cases w with
    | nil => simp at n
    | cons b w' =>
      have hn : w'.length = k := by simpa using n
      cases b
      · rw [iterAngle_cons_false, iterAngleQ_cons_false]
        rw [show ((q : ℝ) / 3) = ((q / 3 : ℚ) : ℝ) by push_cast; rfl]
        exact ih w' (q / 3) hn
      · rw [iterAngle_cons_true, iterAngleQ_cons_true]
        rw [show (1 - (q : ℝ) / 3) = ((1 - q / 3 : ℚ) : ℝ) by push_cast; rfl]
        exact ih (w'.map (!·)) (1 - q / 3) (by simpa using hn)

/-- Exact slope-and-intercept linearity of `iterAngle w`: slope is `±1 / 3^|w|`. -/
lemma iterAngle_affine (w : List Bool) :
    ∃ (c₀ : ℝ) (sgn : Bool),
      ∀ t : ℝ, iterAngle w t = c₀ + (if sgn then -1 else 1) * t / (3 : ℝ) ^ w.length := by
  induction n : w.length generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero n
    subst hw
    exact ⟨0, false, fun t => by simp⟩
  | succ k ih =>
    cases w with
    | nil => simp at n
    | cons b w' =>
      have hn : w'.length = k := by simpa using n
      cases b
      · rcases ih w' hn with ⟨c₀, sgn, h⟩
        refine ⟨c₀, sgn, fun t => ?_⟩
        rw [iterAngle_cons_false, h (t / 3), pow_succ]
        cases sgn <;> simp <;> ring
      · rcases ih (w'.map (!·)) (by simpa using hn) with ⟨c₀, sgn, h⟩
        refine ⟨c₀ + (if sgn then -1 else 1) / (3 : ℝ) ^ k, !sgn, fun t => ?_⟩
        rw [iterAngle_cons_true, h (1 - t / 3), pow_succ]
        cases sgn <;> simp <;> ring

lemma iterAngle_maps_Ioo (w : List Bool) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    iterAngle w t ∈ Set.Ioo (0 : ℝ) 1 := by
  induction n : w.length generalizing w t with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero n
    subst hw; simpa using ht
  | succ k ih =>
    cases w with
    | nil => simp at n
    | cons b w' =>
      have hn : w'.length = k := by simpa using n
      cases b
      · rw [iterAngle_cons_false]
        exact ih w' ⟨by linarith [ht.1], by linarith [ht.2]⟩ hn
      · rw [iterAngle_cons_true]
        exact ih (w'.map (!·)) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using hn)

lemma iterAngle_maps_Icc (w : List Bool) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    iterAngle w t ∈ Set.Icc (0 : ℝ) 1 := by
  induction n : w.length generalizing w t with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero n
    subst hw; simpa using ht
  | succ k ih =>
    cases w with
    | nil => simp at n
    | cons b w' =>
      have hn : w'.length = k := by simpa using n
      cases b
      · rw [iterAngle_cons_false]
        exact ih w' ⟨by linarith [ht.1], by linarith [ht.2]⟩ hn
      · rw [iterAngle_cons_true]
        exact ih (w'.map (!·)) ⟨by linarith [ht.2], by linarith [ht.1]⟩ (by simpa using hn)

lemma iterAngle_injective (w : List Bool) : Function.Injective (iterAngle w) := by
  rcases iterAngle_affine w with ⟨c₀, sgn, h⟩
  intro t₁ t₂ heq
  rw [h t₁, h t₂] at heq
  have hpos : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
  cases sgn <;> simp [hpos.ne'] at heq <;> exact heq

lemma iterAngle_image_Ioo (w : List Bool) {a b : ℝ} (hab : a < b) :
    iterAngle w '' Set.Ioo a b =
      Set.Ioo (min (iterAngle w a) (iterAngle w b)) (max (iterAngle w a) (iterAngle w b)) := by
  rcases iterAngle_affine w with ⟨c₀, sgn, h⟩
  have hpos : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
  ext y
  cases sgn
  · have hlt : iterAngle w a < iterAngle w b := by
      rw [h a, h b]; simp; gcongr
    rw [min_eq_left hlt.le, max_eq_right hlt.le]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [h a, h b, h t]; simp; constructor <;> gcongr
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - c₀) * (3 : ℝ) ^ w.length, ⟨?_, ?_⟩, ?_⟩
      · rw [h a] at hy1; simp at hy1
        have : a / (3 : ℝ) ^ w.length < y - c₀ := by linarith
        rwa [div_lt_iff₀ hpos] at this
      · rw [h b] at hy2; simp at hy2
        have : y - c₀ < b / (3 : ℝ) ^ w.length := by linarith
        rwa [lt_div_iff₀ hpos] at this
      · rw [h]; simp [hpos.ne']
  · have hlt : iterAngle w b < iterAngle w a := by
      rw [h a, h b]; simp only [↓reduceIte, neg_mul, one_mul, neg_div]
      have : a / (3 : ℝ) ^ w.length < b / (3 : ℝ) ^ w.length := by gcongr
      linarith
    rw [min_eq_right hlt.le, max_eq_left hlt.le]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [h a, h b, h t]; simp only [↓reduceIte, neg_mul, one_mul, neg_div]
      have h1 : a / (3 : ℝ) ^ w.length < t / (3 : ℝ) ^ w.length := by gcongr
      have h2 : t / (3 : ℝ) ^ w.length < b / (3 : ℝ) ^ w.length := by gcongr
      constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      refine ⟨(c₀ - y) * (3 : ℝ) ^ w.length, ⟨?_, ?_⟩, ?_⟩
      · rw [h a] at hy2; simp only [↓reduceIte, neg_mul, one_mul, neg_div] at hy2
        have : a / (3 : ℝ) ^ w.length < c₀ - y := by linarith
        rwa [div_lt_iff₀ hpos] at this
      · rw [h b] at hy1; simp only [↓reduceIte, neg_mul, one_mul, neg_div] at hy1
        have : c₀ - y < b / (3 : ℝ) ^ w.length := by linarith
        rwa [lt_div_iff₀ hpos] at this
      · rw [h]; simp only [↓reduceIte, neg_mul, one_mul]; field_simp [hpos.ne']; ring

lemma iterAngle_image_Icc (w : List Bool) {a b : ℝ} (hab : a ≤ b) :
    iterAngle w '' Set.Icc a b =
      Set.Icc (min (iterAngle w a) (iterAngle w b)) (max (iterAngle w a) (iterAngle w b)) := by
  rcases iterAngle_affine w with ⟨c₀, sgn, h⟩
  have hpos : (0 : ℝ) < (3 : ℝ) ^ w.length := by positivity
  ext y
  cases sgn
  · have hle : iterAngle w a ≤ iterAngle w b := by
      rw [h a, h b]; simp; gcongr
    rw [min_eq_left hle, max_eq_right hle]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [h a, h b, h t]; simp; constructor <;> gcongr
    · rintro ⟨hy1, hy2⟩
      refine ⟨(y - c₀) * (3 : ℝ) ^ w.length, ⟨?_, ?_⟩, ?_⟩
      · rw [h a] at hy1; simp at hy1
        have : a / (3 : ℝ) ^ w.length ≤ y - c₀ := by linarith
        rwa [div_le_iff₀ hpos] at this
      · rw [h b] at hy2; simp at hy2
        have : y - c₀ ≤ b / (3 : ℝ) ^ w.length := by linarith
        rwa [le_div_iff₀ hpos] at this
      · rw [h]; simp [hpos.ne']
  · have hle : iterAngle w b ≤ iterAngle w a := by
      rw [h a, h b]; simp only [↓reduceIte, neg_mul, one_mul, neg_div]
      have : a / (3 : ℝ) ^ w.length ≤ b / (3 : ℝ) ^ w.length := by gcongr
      linarith
    rw [min_eq_right hle, max_eq_left hle]
    constructor
    · rintro ⟨t, ⟨ht1, ht2⟩, rfl⟩
      rw [h a, h b, h t]; simp only [↓reduceIte, neg_mul, one_mul, neg_div]
      have h1 : a / (3 : ℝ) ^ w.length ≤ t / (3 : ℝ) ^ w.length := by gcongr
      have h2 : t / (3 : ℝ) ^ w.length ≤ b / (3 : ℝ) ^ w.length := by gcongr
      constructor <;> linarith
    · rintro ⟨hy1, hy2⟩
      refine ⟨(c₀ - y) * (3 : ℝ) ^ w.length, ⟨?_, ?_⟩, ?_⟩
      · rw [h a] at hy2; simp only [↓reduceIte, neg_mul, one_mul, neg_div] at hy2
        have : a / (3 : ℝ) ^ w.length ≤ c₀ - y := by linarith
        rwa [div_le_iff₀ hpos] at this
      · rw [h b] at hy1; simp only [↓reduceIte, neg_mul, one_mul, neg_div] at hy1
        have : c₀ - y ≤ b / (3 : ℝ) ^ w.length := by linarith
        rwa [le_div_iff₀ hpos] at this
      · rw [h]; simp only [↓reduceIte, neg_mul, one_mul]; field_simp [hpos.ne']; ring

/-- Distinct words of the same length map `[0, 1]` to strictly disjoint intervals. -/
lemma iterAngle_disjoint_of_ne {w₁ w₂ : List Bool}
    (hlen : w₁.length = w₂.length) (hne : w₁ ≠ w₂) :
    Disjoint (iterAngle w₁ '' Set.Icc (0 : ℝ) 1) (iterAngle w₂ '' Set.Icc (0 : ℝ) 1) := by
  induction n : w₁.length generalizing w₁ w₂ with
  | zero =>
    have h1 := List.eq_nil_of_length_eq_zero n
    have h2 := List.eq_nil_of_length_eq_zero (hlen.symm.trans n)
    exact (hne (h1.trans h2.symm)).elim
  | succ k ih =>
    cases w₁ with
    | nil => simp at n
    | cons b₁ u₁ =>
      cases w₂ with
      | nil => simp [n] at hlen
      | cons b₂ u₂ =>
        have h1 : u₁.length = k := by simpa using n
        have h2 : u₂.length = k := by
          have : u₁.length = u₂.length := by simpa using hlen
          omega
        cases b₁ <;> cases b₂
        · have hu : u₁ ≠ u₂ := fun h => hne (by rw [h])
          rw [Set.disjoint_left]
          rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
          rw [iterAngle_cons_false, iterAngle_cons_false] at heq
          have hdisj := ih (h1.trans h2.symm) hu h1
          exact Set.disjoint_left.mp hdisj
            ⟨t₁ / 3, ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩, rfl⟩
            ⟨t₂ / 3, ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩, heq⟩
        · by_cases hequ : u₁ = u₂.map (!·)
          · rw [Set.disjoint_left]
            rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
            rw [iterAngle_cons_false, iterAngle_cons_true, hequ] at heq
            have hinj := iterAngle_injective (u₂.map (!·)) heq
            linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
          · rw [Set.disjoint_left]
            rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
            rw [iterAngle_cons_false, iterAngle_cons_true] at heq
            have hdisj := ih (by simp [h1, h2]) hequ h1
            exact Set.disjoint_left.mp hdisj
              ⟨t₁ / 3, ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩, rfl⟩
              ⟨1 - t₂ / 3, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩, heq⟩
        · by_cases hequ : u₁.map (!·) = u₂
          · rw [Set.disjoint_left]
            rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
            rw [iterAngle_cons_true, iterAngle_cons_false, hequ] at heq
            have hinj := iterAngle_injective u₂ heq
            linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
          · rw [Set.disjoint_left]
            rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
            rw [iterAngle_cons_true, iterAngle_cons_false] at heq
            have hdisj := ih (by simp [h1, h2]) hequ (by simpa using h1)
            exact Set.disjoint_left.mp hdisj
              ⟨1 - t₁ / 3, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩, rfl⟩
              ⟨t₂ / 3, ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩, heq⟩
        · have hu : u₁.map (!·) ≠ u₂.map (!·) := by
            intro h
            apply hne; congr 1
            have h2 := congrArg (List.map (!·)) h
            have hmap : ∀ l : List Bool, (l.map (!·)).map (!·) = l := fun l => by
              induction l with
              | nil => rfl
              | cons a l ih => simp [ih]
            simpa [hmap] using h2
          rw [Set.disjoint_left]
          rintro y ⟨t₁, ht₁, rfl⟩ ⟨t₂, ht₂, heq⟩
          rw [iterAngle_cons_true, iterAngle_cons_true] at heq
          have hdisj := ih (by simp [h1, h2]) hu (by simpa using h1)
          exact Set.disjoint_left.mp hdisj
            ⟨1 - t₁ / 3, ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩, rfl⟩
            ⟨1 - t₂ / 3, ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩, heq⟩

/-- Sorted rational endpoints of `iterAngleQ w '' (a, b)`. -/
def shrinkBounds (w : List Bool) (a b : ℚ) : ℚ × ℚ :=
  (min (iterAngleQ w a) (iterAngleQ w b), max (iterAngleQ w a) (iterAngleQ w b))

lemma shrinkBounds_valid (w : List Bool) {a b : ℚ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    0 < (shrinkBounds w a b).1 ∧
    (shrinkBounds w a b).1 < (shrinkBounds w a b).2 ∧
    (shrinkBounds w a b).2 < 1 := by
  have ha' : ((iterAngleQ w a : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← iterAngle_cast]
    exact iterAngle_maps_Ioo w ⟨by exact_mod_cast ha, by exact_mod_cast hab.trans hb⟩
  have hb' : ((iterAngleQ w b : ℚ) : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← iterAngle_cast]
    exact iterAngle_maps_Ioo w ⟨by exact_mod_cast ha.trans hab, by exact_mod_cast hb⟩
  have hne : iterAngleQ w a ≠ iterAngleQ w b := by
    intro heq
    have : iterAngle w (a : ℝ) = iterAngle w (b : ℝ) := by
      rw [iterAngle_cast, iterAngle_cast, heq]
    have hab' := iterAngle_injective w this
    exact hab.ne (by exact_mod_cast hab')
  have ha0 : (0 : ℚ) < iterAngleQ w a := by exact_mod_cast ha'.1
  have ha1 : iterAngleQ w a < 1 := by exact_mod_cast ha'.2
  have hb0 : (0 : ℚ) < iterAngleQ w b := by exact_mod_cast hb'.1
  have hb1 : iterAngleQ w b < 1 := by exact_mod_cast hb'.2
  unfold shrinkBounds
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · simp [min_eq_left hlt.le, max_eq_right hlt.le, ha0, hlt, hb1]
  · simp [min_eq_right hgt.le, max_eq_left hgt.le, hb0, hgt, ha1]

lemma iterAngle_image_Ioo_shrinkBounds (w : List Bool) {a b : ℚ} (hab : a < b) :
    iterAngle w '' Set.Ioo (a : ℝ) (b : ℝ) =
      Set.Ioo ((shrinkBounds w a b).1 : ℝ) ((shrinkBounds w a b).2 : ℝ) := by
  rw [iterAngle_image_Ioo w (by exact_mod_cast hab : (a : ℝ) < b)]
  simp only [shrinkBounds, iterAngle_cast]
  push_cast
  rfl

lemma iterAngle_image_Icc_shrinkBounds (w : List Bool) {a b : ℚ} (hab : a ≤ b) :
    iterAngle w '' Set.Icc (a : ℝ) (b : ℝ) =
      Set.Icc ((shrinkBounds w a b).1 : ℝ) ((shrinkBounds w a b).2 : ℝ) := by
  rw [iterAngle_image_Icc w (by exact_mod_cast hab : (a : ℝ) ≤ b)]
  simp only [shrinkBounds, iterAngle_cast]
  push_cast
  rfl

/-- Maximal-prefix family for a predicate `P` on `List Bool`. -/
def maximalWords (P : List Bool → Prop) : Set (List Bool) :=
  { w | P w ∧ ∀ v, v <+: w → v ≠ w → ¬ P v }

lemma maximalWords_disjoint {P : List Bool → Prop} {w₁ w₂ : List Bool}
    (h1 : w₁ ∈ maximalWords P) (h2 : w₂ ∈ maximalWords P) (hne : w₁ ≠ w₂) :
    Disjoint (Cyl w₁) (Cyl w₂) := by
  rcases cyl_dichotomy w₁ w₂ with hd | hsub | hsub
  · exact hd
  · exfalso
    exact h1.2 w₂ (cyl_subset_iff_prefix.mp hsub) hne.symm h2.1
  · exfalso
    exact h2.2 w₁ (cyl_subset_iff_prefix.mp hsub) hne h1.1

lemma mem_iUnion_maximalWords_iff {P : List Bool → Prop} {s : CantorSeq} :
    (∃ w ∈ maximalWords P, s ∈ Cyl w) ↔ ∃ n : ℕ, P (prefixOf s n) := by
  constructor
  · rintro ⟨w, hw, hs⟩
    refine ⟨w.length, ?_⟩
    rw [mem_cyl_iff_prefixOf.mp hs]
    exact hw.1
  · intro hex
    classical
    let n := Nat.find hex
    refine ⟨prefixOf s n, ⟨Nat.find_spec hex, ?_⟩, mem_cyl_prefixOf s n⟩
    intro v hpre hne hPv
    have hlt : v.length < n := by
      have hle := hpre.length_le
      rw [prefixOf_length] at hle
      refine lt_of_le_of_ne hle fun heq => hne ?_
      rcases hpre with ⟨r, hr⟩
      have hr_nil : r = [] := by
        have hlen := congrArg List.length hr
        simp [heq] at hlen
        exact hlen
      simpa [hr_nil] using hr
    have hv_eq : v = prefixOf s v.length := by
      rcases hpre with ⟨r, hr⟩
      apply List.ext_getElem (by simp)
      intro i h1 h2
      have h3 : i < (prefixOf s n).length := by rw [prefixOf_length]; omega
      have hget : (v ++ r)[i]'(by simp; omega) = (prefixOf s n)[i]'h3 := by
        simp [hr]
      rw [List.getElem_append_left h1, prefixOf_getElem] at hget
      rw [prefixOf_getElem]
      exact hget
    rw [hv_eq] at hPv
    exact Nat.find_min hex hlt hPv

lemma finite_maximalWords_of_bounded {P : List Bool → Prop} {N : ℕ}
    (hbound : ∀ w ∈ maximalWords P, w.length ≤ N) :
    (maximalWords P).Finite := by
  have hsub : maximalWords P ⊆ ⋃ k ∈ Set.Iic N, { w : List Bool | w.length = k } := by
    intro w hw
    exact Set.mem_biUnion (x := w.length) (hbound w hw) rfl
  refine Set.Finite.subset ?_ hsub
  refine (Set.finite_Iic N).biUnion fun k _ => ?_
  have hfin : Set.Finite (Set.range (List.ofFn : (Fin k → Bool) → List Bool)) :=
    Set.finite_range _
  refine hfin.subset fun w (hw : w.length = k) => ?_
  refine ⟨fun i => w[i.1]'(by omega), ?_⟩
  apply List.ext_getElem (by simp [hw])
  intro i h1 h2; simp

end Erdos910
