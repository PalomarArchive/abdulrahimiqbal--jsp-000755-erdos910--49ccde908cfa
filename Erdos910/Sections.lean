module

public import Erdos910.Buckethandle

/-!
# Sections, Strips, Blocks, Side Regions, and Separating Sets in `BH`

This module implements Rudin's section calculus (Sections 1.4–1.5 of Rudin 1958) inside the
tent Knaster buckethandle `BH`:
- Countable family `Sec` of sections `U_k(a, b) = Φ^{-k}(upperOpen a b)` with rational `0 < a < b < 1`;
- Coordinate parameterization `secPt U s t`, strips `U.strip w`, blocks `U.block`, and boxes `U.box`;
- Open side regions `sideLeft U` and `sideRight U` partitioning `(secClosure U)ᶜ`;
- Separating sets `IsSeparating S` and the family `InG S U` ($U \in G(S)$);
- Complete proofs of Rudin's 1.5(a), 1.5(c), 1.4(d), the restriction lemma `S ∩ Q`,
  the maximality lemma `J ∈ G(S ∩ Q) → ∃ V ⊆ J ∩ Q, V ∈ G(S)`, and finite-block intersection.
-/

@[expose] public section

namespace Erdos910

open scoped Topology

/-! ### 1. Sections `Sec`, coordinate maps, strips, and blocks -/

/-- A section of `BH`, indexed by shift depth `k : ℕ` and rational endpoints `0 < a < b < 1`. -/
structure Sec where
  k : ℕ
  a : ℚ
  b : ℚ
  ha : 0 < a
  hab : a < b
  hb : b < 1
deriving DecidableEq

lemma Sec.ext_fields {U V : Sec} (hk : U.k = V.k) (ha : U.a = V.a) (hb : U.b = V.b) : U = V := by
  cases U; cases V; simp_all

instance : Countable Sec := by
  refine Function.Injective.countable (f := fun U : Sec => (U.k, U.a, U.b)) ?_
  intro U V h
  simp only [Prod.mk.injEq] at h
  exact Sec.ext_fields h.1 h.2.1 h.2.2

lemma Sec.ha_real (U : Sec) : (0 : ℝ) < (U.a : ℝ) := by exact_mod_cast U.ha
lemma Sec.hab_real (U : Sec) : (U.a : ℝ) < (U.b : ℝ) := by exact_mod_cast U.hab
lemma Sec.hb_real (U : Sec) : (U.b : ℝ) < 1 := by exact_mod_cast U.hb

/-- Coordinate map `(s, t) ↦ Φ^{-k}(upperArch s t)` on `CantorSeq × [U.a, U.b]`. -/
noncomputable def secPt (U : Sec) (s : CantorSeq) (t : ℝ)
    (ht : t ∈ Set.Icc (U.a : ℝ) (U.b : ℝ)) : BH :=
  (Phi.symm^[U.k]) (uPt s t ⟨le_trans U.ha_real.le ht.1, le_trans ht.2 U.hb_real.le⟩)

lemma secPt_injective (U : Sec) {s₁ s₂ : CantorSeq} {t₁ t₂ : ℝ}
    {ht₁ : t₁ ∈ Set.Icc (U.a : ℝ) (U.b : ℝ)} {ht₂ : t₂ ∈ Set.Icc (U.a : ℝ) (U.b : ℝ)}
    (h : secPt U s₁ t₁ ht₁ = secPt U s₂ t₂ ht₂) : s₁ = s₂ ∧ t₁ = t₂ := by
  unfold secPt at h
  have h1 := (Phi.symm.bijective.iterate U.k).1 h
  exact upperArch_injective (congrArg Subtype.val h1)

/-- The open section `secSet U ⊆ BH`. -/
def secSet (U : Sec) : Set BH :=
  { p | ∃ s : CantorSeq, ∃ t : ℝ, ∃ ht : t ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ),
    p = secPt U s t ⟨ht.1.le, ht.2.le⟩ }

/-- The closed section `secClosure U ⊆ BH`. -/
def secClosure (U : Sec) : Set BH :=
  { p | ∃ s : CantorSeq, ∃ t : ℝ, ∃ ht : t ∈ Set.Icc (U.a : ℝ) (U.b : ℝ),
    p = secPt U s t ht }

/-- Left end of `U` (`t = U.a`). -/
def secEnd0 (U : Sec) : Set BH :=
  { p | ∃ s : CantorSeq, p = secPt U s (U.a : ℝ) ⟨le_rfl, U.hab_real.le⟩ }

/-- Right end of `U` (`t = U.b`). -/
def secEnd1 (U : Sec) : Set BH :=
  { p | ∃ s : CantorSeq, p = secPt U s (U.b : ℝ) ⟨U.hab_real.le, le_rfl⟩ }

/-- Both ends of `U`. -/
def secEnds (U : Sec) : Set BH :=
  secEnd0 U ∪ secEnd1 U

/-- Single open arc-component (fiber) of `U` at strand `s`. -/
def secFiber (U : Sec) (s : CantorSeq) : Set BH :=
  { p | ∃ t : ℝ, ∃ ht : t ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ),
    p = secPt U s t ⟨ht.1.le, ht.2.le⟩ }

/-- Closed arc-component (fiber) of `U` at strand `s`. -/
def secFiberClosure (U : Sec) (s : CantorSeq) : Set BH :=
  { p | ∃ t : ℝ, ∃ ht : t ∈ Set.Icc (U.a : ℝ) (U.b : ℝ),
    p = secPt U s t ht }

lemma mem_secSet_iff {U : Sec} {p : BH} :
    p ∈ secSet U ↔ ∃ s : CantorSeq, ∃ t ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ),
      ((Phi^[U.k]) p).1 = upperArch s t := by
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    refine ⟨s, t, ht, ?_⟩
    simp [secPt, uPt]
  · rintro ⟨s, t, ht, heq⟩
    refine ⟨s, t, ht, ?_⟩
    unfold secPt
    have h1 : (Phi^[U.k]) p = uPt s t ⟨le_trans U.ha_real.le ht.1.le, le_trans ht.2.le U.hb_real.le⟩ :=
      Subtype.ext heq
    rw [← h1, Phi_symm_iter_apply_iter]

lemma mem_secClosure_iff {U : Sec} {p : BH} :
    p ∈ secClosure U ↔ ∃ s : CantorSeq, ∃ t ∈ Set.Icc (U.a : ℝ) (U.b : ℝ),
      ((Phi^[U.k]) p).1 = upperArch s t := by
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    refine ⟨s, t, ht, ?_⟩
    simp [secPt, uPt]
  · rintro ⟨s, t, ht, heq⟩
    refine ⟨s, t, ht, ?_⟩
    unfold secPt
    have h1 : (Phi^[U.k]) p = uPt s t ⟨le_trans U.ha_real.le ht.1, le_trans ht.2 U.hb_real.le⟩ :=
      Subtype.ext heq
    rw [← h1, Phi_symm_iter_apply_iter]

lemma secSet_subset_secClosure (U : Sec) : secSet U ⊆ secClosure U := by
  rintro p ⟨s, t, ht, rfl⟩; exact ⟨s, t, ⟨ht.1.le, ht.2.le⟩, rfl⟩

lemma secEnds_subset_secClosure (U : Sec) : secEnds U ⊆ secClosure U := by
  rintro p (⟨s, rfl⟩ | ⟨s, rfl⟩)
  · exact ⟨s, U.a, ⟨le_rfl, U.hab_real.le⟩, rfl⟩
  · exact ⟨s, U.b, ⟨U.hab_real.le, le_rfl⟩, rfl⟩

lemma secClosure_diff_secSet (U : Sec) : secClosure U \ secSet U = secEnds U := by
  ext p
  constructor
  · rintro ⟨⟨s, t, ht, rfl⟩, hnot⟩
    rcases eq_or_lt_of_le ht.1 with h1 | h1
    · left; refine ⟨s, ?_⟩; subst h1; rfl
    · rcases eq_or_lt_of_le ht.2 with h2 | h2
      · right; refine ⟨s, ?_⟩; subst h2; rfl
      · exact (hnot ⟨s, t, ⟨h1, h2⟩, rfl⟩).elim
  · intro h
    refine ⟨secEnds_subset_secClosure U h, ?_⟩
    rintro ⟨s', t', ht', heq⟩
    rcases h with ⟨s, rfl⟩ | ⟨s, rfl⟩
    · have := (secPt_injective U heq).2; linarith [ht'.1]
    · have := (secPt_injective U heq).2; linarith [ht'.2]

lemma secSet_nonempty (U : Sec) : (secSet U).Nonempty := by
  let mid : ℝ := ((U.a : ℝ) + (U.b : ℝ)) / 2
  have hmid : mid ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ) :=
    ⟨by dsimp only [mid]; linarith [U.hab_real], by dsimp only [mid]; linarith [U.hab_real]⟩
  exact ⟨secPt U (fun _ => false) mid ⟨hmid.1.le, hmid.2.le⟩, fun _ => false, mid, hmid, rfl⟩

lemma continuous_secPt (U : Sec) :
    Continuous (fun p : CantorSeq × Set.Icc (U.a : ℝ) (U.b : ℝ) => secPt U p.1 p.2.1 p.2.2) := by
  unfold secPt
  refine (Phi.symm.continuous.iterate U.k).comp ?_
  rw [continuous_induced_rng]
  exact continuous_upperArch.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

lemma continuous_secPt_left (U : Sec) (t : ℝ) (ht : t ∈ Set.Icc (U.a : ℝ) (U.b : ℝ)) :
    Continuous (fun s : CantorSeq => secPt U s t ht) :=
  (continuous_secPt U).comp (continuous_id.prodMk (continuous_const (y := (⟨t, ht⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)))))

lemma continuous_secPt_right (U : Sec) (s : CantorSeq) :
    Continuous (fun t : Set.Icc (U.a : ℝ) (U.b : ℝ) => secPt U s t.1 t.2) :=
  (continuous_secPt U).comp ((continuous_const (y := s)).prodMk continuous_id)

lemma isCompact_secClosure (U : Sec) : IsCompact (secClosure U) := by
  have heq : secClosure U =
      (fun p : CantorSeq × Set.Icc (U.a : ℝ) (U.b : ℝ) => secPt U p.1 p.2.1 p.2.2) '' Set.univ := by
    ext q; simp [secClosure, eq_comm]
  rw [heq]
  exact isCompact_univ.image (continuous_secPt U)

lemma isClosed_secClosure (U : Sec) : IsClosed (secClosure U) :=
  (isCompact_secClosure U).isClosed

lemma isCompact_secEnd0 (U : Sec) : IsCompact (secEnd0 U) := by
  have heq : secEnd0 U =
      (fun s : CantorSeq => secPt U s (U.a : ℝ) ⟨le_rfl, U.hab_real.le⟩) '' Set.univ := by
    ext q; simp [secEnd0, eq_comm]
  rw [heq]
  exact isCompact_univ.image (continuous_secPt_left U (U.a : ℝ) ⟨le_rfl, U.hab_real.le⟩)

lemma isCompact_secEnd1 (U : Sec) : IsCompact (secEnd1 U) := by
  have heq : secEnd1 U =
      (fun s : CantorSeq => secPt U s (U.b : ℝ) ⟨U.hab_real.le, le_rfl⟩) '' Set.univ := by
    ext q; simp [secEnd1, eq_comm]
  rw [heq]
  exact isCompact_univ.image (continuous_secPt_left U (U.b : ℝ) ⟨U.hab_real.le, le_rfl⟩)

lemma isOpen_secSet (U : Sec) : IsOpen (secSet U) := by
  -- Express `secSet U` as `(Phi^[U.k]) ⁻¹' { q | 0 < py q.1 ∧ U.a < recoverUpperT q.1 ∧ recoverUpperT q.1 < U.b }`!
  have heq : secSet U = (Phi^[U.k]) ⁻¹'
      { q : BH | 0 < py q.1 ∧ (U.a : ℝ) < recoverUpperT q.1 ∧ recoverUpperT q.1 < (U.b : ℝ) } := by
    ext p
    rw [mem_secSet_iff, Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨s, t, ht, hpeq⟩
      rw [hpeq, py_upperArch_pos_iff, recoverUpperT_upperArch]
      exact ⟨⟨lt_trans U.ha_real ht.1, lt_trans ht.2 U.hb_real⟩, ht.1, ht.2⟩
    · rintro ⟨hy, ha, hb⟩
      rcases (Phi^[U.k] p).2 with ⟨s, t, _, hpeq⟩ | h
      · rw [hpeq, recoverUpperT_upperArch] at ha hb
        exact ⟨s, t, ⟨ha, hb⟩, hpeq⟩
      · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, hpeq⟩
        rw [hpeq] at hy; linarith [py_lowerArch_nonpos k s ht]
  rw [heq]
  refine IsOpen.preimage (Phi.continuous.iterate U.k) ?_
  -- `{ q : BH | 0 < py q.1 ∧ U.a < recoverUpperT q.1 ∧ recoverUpperT q.1 < U.b }` is open in `BH`!
  have hpyOpen : IsOpen { q : BH | 0 < py q.1 } :=
    isOpen_lt continuous_const (continuous_py.comp continuous_subtype_val)
  have hsub : Set.MapsTo (Subtype.val : BH → EuclideanSpace ℝ (Fin 2))
      { q : BH | 0 < py q.1 } { x | recoverUpperC x ≤ 1 / 3 } := by
    rintro ⟨x, hx⟩ hy
    have hy' : 0 < py x := hy
    rcases hx with ⟨s, t, _, rfl⟩ | h
    · change recoverUpperC (upperArch s t) ≤ 1 / 3
      rw [recoverUpperC_upperArch]; exact cantorVal_le_one_third s
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
      linarith [py_lowerArch_nonpos k s ht]
  have hcontT : ContinuousOn (fun q : BH => recoverUpperT q.1) { q : BH | 0 < py q.1 } :=
    continuousOn_recoverUpperT.comp continuous_subtype_val.continuousOn hsub
  have hpre : IsOpen ((Subtype.val : { q : BH | 0 < py q.1 } → BH) ⁻¹'
      { q : BH | (U.a : ℝ) < recoverUpperT q.1 ∧ recoverUpperT q.1 < (U.b : ℝ) }) :=
    (isOpen_Ioo (a := (U.a : ℝ)) (b := (U.b : ℝ))).preimage
      (continuousOn_iff_continuous_domRestrict.mp hcontT)
  have himg := hpyOpen.isOpenMap_subtype_val _ hpre
  have hset : { q : BH | 0 < py q.1 ∧ (U.a : ℝ) < recoverUpperT q.1 ∧ recoverUpperT q.1 < (U.b : ℝ) } =
      Subtype.val '' ((Subtype.val : { q : BH | 0 < py q.1 } → BH) ⁻¹'
        { q : BH | (U.a : ℝ) < recoverUpperT q.1 ∧ recoverUpperT q.1 < (U.b : ℝ) }) := by
    ext q; simp
  rw [hset]; exact himg

lemma closure_secSet (U : Sec) : closure (secSet U) = secClosure U := by
  apply subset_antisymm
  · exact closure_minimal (secSet_subset_secClosure U) (isClosed_secClosure U)
  · rintro _ ⟨s, t, ht, rfl⟩
    rw [mem_closure_iff]
    intro O hO hpO
    -- Continuous curve `r ↦ secPt U s r` hits `O` on an open interval around `t` in `[a, b]`!
    have hcont : Continuous (fun r : Set.Icc (U.a : ℝ) (U.b : ℝ) => secPt U s r.1 r.2) :=
      (continuous_secPt U).comp (continuous_const.prodMk continuous_id)
    have hpreO : IsOpen { r : Set.Icc (U.a : ℝ) (U.b : ℝ) | secPt U s r.1 r.2 ∈ O } :=
      hO.preimage hcont
    rcases Metric.isOpen_iff.mp hpreO ⟨t, ht⟩ hpO with ⟨δ, hδ, hball⟩
    let ε := min (δ / 2) (((U.b : ℝ) - (U.a : ℝ)) / 4)
    have hε : 0 < ε := lt_min (by linarith) (by linarith [U.hab_real])
    let r : ℝ := if t ≤ ((U.a : ℝ) + (U.b : ℝ)) / 2 then t + ε else t - ε
    have hrIoo : r ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ) := by
      dsimp only [r]
      split_ifs with hle
      · exact ⟨by linarith [ht.1], by linarith [min_le_right (δ / 2) (((U.b : ℝ) - (U.a : ℝ)) / 4)]⟩
      · exact ⟨by linarith [min_le_right (δ / 2) (((U.b : ℝ) - (U.a : ℝ)) / 4)], by linarith [ht.2]⟩
    have hrDist : dist (⟨r, ⟨hrIoo.1.le, hrIoo.2.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)) ⟨t, ht⟩ < δ := by
      rw [Subtype.dist_eq, Real.dist_eq]
      dsimp only [r]
      split_ifs
      · rw [add_sub_cancel_left, abs_of_pos hε]
        linarith [min_le_left (δ / 2) (((U.b : ℝ) - (U.a : ℝ)) / 4)]
      · rw [sub_sub_cancel_left, abs_neg, abs_of_pos hε]
        linarith [min_le_left (δ / 2) (((U.b : ℝ) - (U.a : ℝ)) / 4)]
    exact ⟨secPt U s r ⟨hrIoo.1.le, hrIoo.2.le⟩, hball hrDist, s, r, hrIoo, rfl⟩

/-- Strip of `U` determined by a binary cylinder word `w : List Bool`. -/
def Sec.strip (U : Sec) (w : List Bool) : Sec :=
  let bd := shrinkBounds w U.a U.b
  have hv := shrinkBounds_valid w U.ha U.hab U.hb
  ⟨U.k + w.length, bd.1, bd.2, hv.1, hv.2.1, hv.2.2⟩

/-- Block of `U` determined by rational subinterval `[a', b'] ⊆ [U.a, U.b]`. -/
def Sec.block (U : Sec) (a' b' : ℚ) (ha' : U.a ≤ a') (hab' : a' < b') (hb' : b' ≤ U.b) : Sec :=
  ⟨U.k, a', b', lt_of_lt_of_le U.ha ha', hab', lt_of_le_of_lt hb' U.hb⟩

/-- Box inside `U`: strip `w` of block `(a', b')`. -/
def Sec.box (U : Sec) (w : List Bool) (a' b' : ℚ)
    (ha' : U.a ≤ a') (hab' : a' < b') (hb' : b' ≤ U.b) : Sec :=
  (U.block a' b' ha' hab' hb').strip w

@[simp] lemma Sec.strip_nil (U : Sec) : U.strip [] = U := by
  apply Sec.ext_fields
  · simp [Sec.strip]
  · simp [Sec.strip, shrinkBounds, min_eq_left U.hab.le]
  · simp [Sec.strip, shrinkBounds, max_eq_right U.hab.le]

lemma secSet_strip (U : Sec) (w : List Bool) :
    secSet (U.strip w) =
      { p | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ),
        p = secPt U s t ⟨ht.1.le, ht.2.le⟩ } := by
  ext p
  rw [mem_secSet_iff]
  constructor
  · rintro ⟨s', t', ht', hpeq⟩
    have ht'' : t' ∈ iterAngle w '' Set.Ioo (U.a : ℝ) (U.b : ℝ) := by
      rw [iterAngle_image_Ioo_shrinkBounds w U.hab]; exact ht'
    rcases ht'' with ⟨t, ht, rfl⟩
    let s := liftWord w s'
    have hsCyl : s ∈ Cyl w := liftWord_mem_cyl w s'
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans U.ha_real.le ht.1.le, le_trans ht.2.le U.hb_real.le⟩
    refine ⟨s, hsCyl, t, ht, ?_⟩
    -- Compare `(Phi^[U.k + w.length])` on both sides!
    apply (Phi.bijective.iterate (U.k + w.length)).1
    have hL : ((Phi^[U.k + w.length]) p).1 = upperArch s' (iterAngle w t) := hpeq
    have hR : ((Phi^[U.k + w.length]) (secPt U s t ⟨ht.1.le, ht.2.le⟩)).1 =
        upperArch s' (iterAngle w t) := by
      unfold secPt
      rw [show U.k + w.length = w.length + U.k by omega, Function.iterate_add_apply,
        Phi_iter_apply_symm_iter]
      have hiter := Phi_iter_upperArch hsCyl htIcc
      rwa [psi_iterate_liftWord] at hiter
    exact Subtype.ext (hL.trans hR.symm)
  · rintro ⟨s, hsCyl, t, ht, rfl⟩
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans U.ha_real.le ht.1.le, le_trans ht.2.le U.hb_real.le⟩
    refine ⟨psi^[w.length] s, iterAngle w t, ?_, ?_⟩
    · dsimp only [Sec.strip]
      rw [← iterAngle_image_Ioo_shrinkBounds w U.hab]
      exact ⟨t, ht, rfl⟩
    · dsimp only [Sec.strip]
      unfold secPt
      rw [show U.k + w.length = w.length + U.k by omega, Function.iterate_add_apply,
        Phi_iter_apply_symm_iter]
      exact Phi_iter_upperArch hsCyl htIcc

lemma secClosure_strip (U : Sec) (w : List Bool) :
    secClosure (U.strip w) =
      { p | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Icc (U.a : ℝ) (U.b : ℝ),
        p = secPt U s t ht } := by
  ext p
  rw [mem_secClosure_iff]
  constructor
  · rintro ⟨s', t', ht', hpeq⟩
    have ht'' : t' ∈ iterAngle w '' Set.Icc (U.a : ℝ) (U.b : ℝ) := by
      rw [iterAngle_image_Icc_shrinkBounds w U.hab.le]; exact ht'
    rcases ht'' with ⟨t, ht, rfl⟩
    let s := liftWord w s'
    have hsCyl : s ∈ Cyl w := liftWord_mem_cyl w s'
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans U.ha_real.le ht.1, le_trans ht.2 U.hb_real.le⟩
    refine ⟨s, hsCyl, t, ht, ?_⟩
    apply (Phi.bijective.iterate (U.k + w.length)).1
    have hL : ((Phi^[U.k + w.length]) p).1 = upperArch s' (iterAngle w t) := hpeq
    have hR : ((Phi^[U.k + w.length]) (secPt U s t ht)).1 = upperArch s' (iterAngle w t) := by
      unfold secPt
      rw [show U.k + w.length = w.length + U.k by omega, Function.iterate_add_apply,
        Phi_iter_apply_symm_iter]
      have hiter := Phi_iter_upperArch hsCyl htIcc
      rwa [psi_iterate_liftWord] at hiter
    exact Subtype.ext (hL.trans hR.symm)
  · rintro ⟨s, hsCyl, t, ht, rfl⟩
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans U.ha_real.le ht.1, le_trans ht.2 U.hb_real.le⟩
    refine ⟨psi^[w.length] s, iterAngle w t, ?_, ?_⟩
    · dsimp only [Sec.strip]
      rw [← iterAngle_image_Icc_shrinkBounds w U.hab.le]
      exact ⟨t, ht, rfl⟩
    · dsimp only [Sec.strip]
      unfold secPt
      rw [show U.k + w.length = w.length + U.k by omega, Function.iterate_add_apply,
        Phi_iter_apply_symm_iter]
      exact Phi_iter_upperArch hsCyl htIcc

lemma secSet_strip_subset (U : Sec) (w : List Bool) : secSet (U.strip w) ⊆ secSet U := by
  rw [secSet_strip]; rintro p ⟨s, _, t, ht, rfl⟩; exact ⟨s, t, ht, rfl⟩

lemma secClosure_strip_subset (U : Sec) (w : List Bool) : secClosure (U.strip w) ⊆ secClosure U := by
  rw [secClosure_strip]; rintro p ⟨s, _, t, ht, rfl⟩; exact ⟨s, t, ht, rfl⟩

/-- Explicit end-matching for strips: either `End0 ⊆ End0, End1 ⊆ End1` or swapped! -/
lemma secEnds_strip_cases (U : Sec) (w : List Bool) :
    (secEnd0 (U.strip w) = { p | ∃ s ∈ Cyl w, p = secPt U s U.a ⟨le_rfl, U.hab_real.le⟩ } ∧
     secEnd1 (U.strip w) = { p | ∃ s ∈ Cyl w, p = secPt U s U.b ⟨U.hab_real.le, le_rfl⟩ }) ∨
    (secEnd0 (U.strip w) = { p | ∃ s ∈ Cyl w, p = secPt U s U.b ⟨U.hab_real.le, le_rfl⟩ } ∧
     secEnd1 (U.strip w) = { p | ∃ s ∈ Cyl w, p = secPt U s U.a ⟨le_rfl, U.hab_real.le⟩ }) := by
  have hmatch (q : ℚ) (hq : q ∈ Set.Icc U.a U.b) :
      { p : BH | ∃ s' : CantorSeq,
          ((Phi^[U.k + w.length]) p).1 = upperArch s' (iterAngle w (q : ℝ)) } =
      { p : BH | ∃ s ∈ Cyl w, p = secPt U s (q : ℝ)
          ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩ } := by
    ext p
    have hqIcc : (q : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans U.ha_real.le (by exact_mod_cast hq.1),
       le_trans (by exact_mod_cast hq.2) U.hb_real.le⟩
    constructor
    · rintro ⟨s', hpeq⟩
      let s := liftWord w s'
      have hsCyl : s ∈ Cyl w := liftWord_mem_cyl w s'
      refine ⟨s, hsCyl, ?_⟩
      apply (Phi.bijective.iterate (U.k + w.length)).1
      have hR : ((Phi^[U.k + w.length]) (secPt U s (q : ℝ)
          ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩)).1 =
          upperArch s' (iterAngle w (q : ℝ)) := by
        unfold secPt
        rw [show U.k + w.length = w.length + U.k by omega, Function.iterate_add_apply,
          Phi_iter_apply_symm_iter]
        have hiter := Phi_iter_upperArch hsCyl hqIcc
        rwa [psi_iterate_liftWord] at hiter
      exact Subtype.ext (hpeq.trans hR.symm)
    · rintro ⟨s, hsCyl, rfl⟩
      refine ⟨psi^[w.length] s, ?_⟩
      unfold secPt
      rw [show U.k + w.length = w.length + U.k by omega, Function.iterate_add_apply,
        Phi_iter_apply_symm_iter]
      exact Phi_iter_upperArch hsCyl hqIcc
  have hend0_eq : secEnd0 (U.strip w) =
      { p : BH | ∃ s' : CantorSeq, ((Phi^[U.k + w.length]) p).1 = upperArch s' ((U.strip w).a : ℝ) } := by
    ext p; constructor
    · rintro ⟨s', rfl⟩; exact ⟨s', by simp [secPt, uPt, Sec.strip]⟩
    · rintro ⟨s', heq⟩
      refine ⟨s', ?_⟩
      unfold secPt
      have h1 : (Phi^[U.k + w.length]) p = uPt s' ((U.strip w).a : ℝ)
          ⟨(U.strip w).ha_real.le, (U.strip w).hab_real.le.trans (U.strip w).hb_real.le⟩ :=
        Subtype.ext heq
      rw [← h1]; simp [Sec.strip]
  have hend1_eq : secEnd1 (U.strip w) =
      { p : BH | ∃ s' : CantorSeq, ((Phi^[U.k + w.length]) p).1 = upperArch s' ((U.strip w).b : ℝ) } := by
    ext p; constructor
    · rintro ⟨s', rfl⟩; exact ⟨s', by simp [secPt, uPt, Sec.strip]⟩
    · rintro ⟨s', heq⟩
      refine ⟨s', ?_⟩
      unfold secPt
      have h1 : (Phi^[U.k + w.length]) p = uPt s' ((U.strip w).b : ℝ)
          ⟨(U.strip w).ha_real.le.trans (U.strip w).hab_real.le, (U.strip w).hb_real.le⟩ :=
        Subtype.ext heq
      rw [← h1]; simp [Sec.strip]
  rcases le_total (iterAngleQ w U.a) (iterAngleQ w U.b) with hle | hle
  · left
    have ha : ((U.strip w).a : ℝ) = iterAngle w (U.a : ℝ) := by
      simp [Sec.strip, shrinkBounds, min_eq_left hle, iterAngle_cast]
    have hb : ((U.strip w).b : ℝ) = iterAngle w (U.b : ℝ) := by
      simp [Sec.strip, shrinkBounds, max_eq_right hle, iterAngle_cast]
    rw [hend0_eq, hend1_eq, ha, hb]
    exact ⟨hmatch U.a ⟨le_rfl, U.hab.le⟩, hmatch U.b ⟨U.hab.le, le_rfl⟩⟩
  · right
    have ha : ((U.strip w).a : ℝ) = iterAngle w (U.b : ℝ) := by
      simp [Sec.strip, shrinkBounds, min_eq_right hle, iterAngle_cast]
    have hb : ((U.strip w).b : ℝ) = iterAngle w (U.a : ℝ) := by
      simp [Sec.strip, shrinkBounds, max_eq_left hle, iterAngle_cast]
    rw [hend0_eq, hend1_eq, ha, hb]
    exact ⟨hmatch U.b ⟨U.hab.le, le_rfl⟩, hmatch U.a ⟨le_rfl, U.hab.le⟩⟩

lemma secEnds_strip_subset (U : Sec) (w : List Bool) : secEnds (U.strip w) ⊆ secEnds U := by
  rcases secEnds_strip_cases U w with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rintro p (hp | hp)
    · rw [h0] at hp; rcases hp with ⟨s, _, rfl⟩; exact Or.inl ⟨s, rfl⟩
    · rw [h1] at hp; rcases hp with ⟨s, _, rfl⟩; exact Or.inr ⟨s, rfl⟩
  · rintro p (hp | hp)
    · rw [h0] at hp; rcases hp with ⟨s, _, rfl⟩; exact Or.inr ⟨s, rfl⟩
    · rw [h1] at hp; rcases hp with ⟨s, _, rfl⟩; exact Or.inl ⟨s, rfl⟩

/-- Concatenating strips: `(U.strip u).strip v` is a strip of `U`! -/
def stripConcatWord (u v : List Bool) : List Bool :=
  u ++ match u.getLast? with | none => v | some b => flipWord b v

lemma secSet_strip_strip (U : Sec) (u v : List Bool) :
    secSet ((U.strip u).strip v) = secSet (U.strip (stripConcatWord u v)) := by
  ext p
  rw [secSet_strip, secSet_strip]
  constructor
  · rintro ⟨s', hs'v, t', ht', hpeq⟩
    -- `p ∈ secSet (U.strip u)` as well!
    have hpMem : p ∈ secSet (U.strip u) := ⟨s', t', ht', hpeq⟩
    rw [secSet_strip] at hpMem
    rcases hpMem with ⟨s, hsu, t, ht, rfl⟩
    -- Show `psi^[u.length] s = s'`!
    have hpsi : psi^[u.length] s = s' := by
      have h1 := congrArg (fun q : BH => ((Phi^[U.k + u.length]) q).1) hpeq
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans U.ha_real.le ht.1.le, le_trans ht.2.le U.hb_real.le⟩
      have hL : ((Phi^[U.k + u.length]) (secPt U s t ⟨ht.1.le, ht.2.le⟩)).1 =
          upperArch (psi^[u.length] s) (iterAngle u t) := by
        unfold secPt
        rw [show U.k + u.length = u.length + U.k by omega, Function.iterate_add_apply,
          Phi_iter_apply_symm_iter]
        exact Phi_iter_upperArch hsu htIcc
      have hR : ((Phi^[U.k + u.length]) (secPt (U.strip u) s' t' ⟨ht'.1.le, ht'.2.le⟩)).1 =
          upperArch s' t' := by simp [secPt, uPt, Sec.strip]
      rw [hL, hR] at h1
      exact (upperArch_injective h1).1
    refine ⟨s, ?_, t, ht, rfl⟩
    rw [← hpsi] at hs'v
    exact (psi_iterate_mem_cyl_iff hsu).mp hs'v
  · rintro ⟨s, hs, t, ht, rfl⟩
    have hsu : s ∈ Cyl u := cyl_append_subset u _ hs
    have hpsi : psi^[u.length] s ∈ Cyl v := (psi_iterate_mem_cyl_iff hsu).mpr hs
    have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨le_trans U.ha_real.le ht.1.le, le_trans ht.2.le U.hb_real.le⟩
    have ht' : iterAngle u t ∈ Set.Ioo ((U.strip u).a : ℝ) ((U.strip u).b : ℝ) := by
      change iterAngle u t ∈ Set.Ioo ((shrinkBounds u U.a U.b).1 : ℝ) ((shrinkBounds u U.a U.b).2 : ℝ)
      rw [← iterAngle_image_Ioo_shrinkBounds u U.hab]
      exact ⟨t, ht, rfl⟩
    refine ⟨psi^[u.length] s, hpsi, iterAngle u t, ht', ?_⟩
    apply (Phi.bijective.iterate (U.k + u.length)).1
    have hL : ((Phi^[U.k + u.length]) (secPt U s t ⟨ht.1.le, ht.2.le⟩)).1 =
        upperArch (psi^[u.length] s) (iterAngle u t) := by
      unfold secPt
      rw [show U.k + u.length = u.length + U.k by omega, Function.iterate_add_apply,
        Phi_iter_apply_symm_iter]
      exact Phi_iter_upperArch hsu htIcc
    have hR : ((Phi^[U.k + u.length]) (secPt (U.strip u) (psi^[u.length] s) (iterAngle u t)
        ⟨ht'.1.le, ht'.2.le⟩)).1 = upperArch (psi^[u.length] s) (iterAngle u t) := by
      simp [secPt, uPt, Sec.strip]
    exact Subtype.ext (hL.trans hR.symm)

lemma Sec.strip_strip_eq (U : Sec) (u v : List Bool) :
    (U.strip u).strip v = U.strip (stripConcatWord u v) := by
  have hset := secSet_strip_strip U u v
  have hlen : ((U.strip u).strip v).k = (U.strip (stripConcatWord u v)).k := by
    simp [Sec.strip, stripConcatWord]; cases u.getLast? <;> simp [Nat.add_assoc]
  have hIoo : Set.Ioo (((U.strip u).strip v).a : ℝ) (((U.strip u).strip v).b : ℝ) =
      Set.Ioo ((U.strip (stripConcatWord u v)).a : ℝ) ((U.strip (stripConcatWord u v)).b : ℝ) := by
    ext t
    constructor
    · intro ht
      let p := secPt ((U.strip u).strip v) (fun _ => false) t ⟨ht.1.le, ht.2.le⟩
      have hp : p ∈ secSet (U.strip (stripConcatWord u v)) := hset ▸ ⟨fun _ => false, t, ht, rfl⟩
      rw [mem_secSet_iff] at hp
      rcases hp with ⟨s', t', ht', heq⟩
      rw [← hlen] at heq
      have hp0 : ((Phi^[((U.strip u).strip v).k]) p).1 = upperArch (fun _ => false) t := by
        simp [p, secPt, uPt]
      rw [hp0] at heq
      exact (upperArch_injective heq).2 ▸ ht'
    · intro ht
      let p := secPt (U.strip (stripConcatWord u v)) (fun _ => false) t ⟨ht.1.le, ht.2.le⟩
      have hp : p ∈ secSet ((U.strip u).strip v) := hset.symm ▸ ⟨fun _ => false, t, ht, rfl⟩
      rw [mem_secSet_iff] at hp
      rcases hp with ⟨s', t', ht', heq⟩
      rw [hlen] at heq
      have hp0 : ((Phi^[(U.strip (stripConcatWord u v)).k]) p).1 = upperArch (fun _ => false) t := by
        simp [p, secPt, uPt]
      rw [hp0] at heq
      exact (upperArch_injective heq).2 ▸ ht'
  apply Sec.ext_fields hlen
  · have hinf : (((U.strip u).strip v).a : ℝ) = ((U.strip (stripConcatWord u v)).a : ℝ) := by
      have h1 := csInf_Ioo ((U.strip u).strip v).hab_real
      have h2 := csInf_Ioo (U.strip (stripConcatWord u v)).hab_real
      rw [← h1, ← h2, hIoo]
    exact_mod_cast hinf
  · have hsup : (((U.strip u).strip v).b : ℝ) = ((U.strip (stripConcatWord u v)).b : ℝ) := by
      have h1 := csSup_Ioo ((U.strip u).strip v).hab_real
      have h2 := csSup_Ioo (U.strip (stripConcatWord u v)).hab_real
      rw [← h1, ← h2, hIoo]
    exact_mod_cast hsup

lemma secSet_box (U : Sec) (w : List Bool) (a' b' : ℚ)
    (ha' : U.a ≤ a') (hab' : a' < b') (hb' : b' ≤ U.b) :
    secSet (U.box w a' b' ha' hab' hb') =
      { p | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Ioo (a' : ℝ) (b' : ℝ),
        p = secPt U s t ⟨le_trans (by exact_mod_cast ha') ht.1.le,
          le_trans ht.2.le (by exact_mod_cast hb')⟩ } := by
  unfold Sec.box
  rw [secSet_strip]
  ext p; constructor <;> rintro ⟨s, hsw, t, ht, rfl⟩ <;> exact ⟨s, hsw, t, ht, rfl⟩

lemma secClosure_box (U : Sec) (w : List Bool) (a' b' : ℚ)
    (ha' : U.a ≤ a') (hab' : a' < b') (hb' : b' ≤ U.b) :
    secClosure (U.box w a' b' ha' hab' hb') =
      { p | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Icc (a' : ℝ) (b' : ℝ),
        p = secPt U s t ⟨le_trans (by exact_mod_cast ha') ht.1,
          le_trans ht.2 (by exact_mod_cast hb')⟩ } := by
  unfold Sec.box
  rw [secClosure_strip]
  ext p; constructor <;> rintro ⟨s, hsw, t, ht, rfl⟩ <;> exact ⟨s, hsw, t, ht, rfl⟩

/-- Neighborhood basis of `BH \ {originBH}` by sections: every open `O ∋ p ≠ originBH` contains
`secClosure W` for some section `W` with `p ∈ secSet W`. -/
lemma exists_sec_in_open {O : Set BH} (hO : IsOpen O) {p : BH} (hp : p ∈ O) (hp0 : p ≠ originBH) :
    ∃ W : Sec, p ∈ secSet W ∧ secClosure W ⊆ O := by
  rcases exists_iter_py_pos hp0 with ⟨k, hk⟩
  have hO' : IsOpen ((Phi^[k]) '' O) := by
    have heq : (Phi^[k]) '' O = (Phi.symm^[k]) ⁻¹' O := by
      ext y; constructor
      · rintro ⟨x, hx, rfl⟩; simpa using hx
      · intro hy; exact ⟨Phi.symm^[k] y, hy, by simp⟩
    rw [heq]; exact hO.preimage (Phi.symm.continuous.iterate k)
  rcases (Phi^[k] p).2 with ⟨s₀, t₀, _, hpeq⟩ | h
  · have ht₀ : t₀ ∈ Set.Ioo (0 : ℝ) 1 := (py_upperArch_pos_iff s₀ t₀).mp (hpeq ▸ hk)
    -- Pull `O'` back along continuous `(s, t) ↦ uPt s t`!
    let f : CantorSeq × Set.Icc (0 : ℝ) 1 → BH := fun x => uPt x.1 x.2.1 x.2.2
    have hf : Continuous f := by
      rw [continuous_induced_rng]
      exact continuous_upperArch.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hpre : IsOpen (f ⁻¹' ((Phi^[k]) '' O)) := hO'.preimage hf
    have hmem : (s₀, ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩) ∈ f ⁻¹' ((Phi^[k]) '' O) := by
      show uPt s₀ t₀ ⟨ht₀.1.le, ht₀.2.le⟩ ∈ (Phi^[k]) '' O
      rw [show uPt s₀ t₀ ⟨ht₀.1.le, ht₀.2.le⟩ = Phi^[k] p from Subtype.ext hpeq.symm]
      exact ⟨p, hp, rfl⟩
    rw [isOpen_prod_iff] at hpre
    rcases hpre s₀ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩ hmem with ⟨U₁, U₂, hU₁, hU₂, hs₀, ht₀U, hprod⟩
    rcases exists_cyl_subset_of_isOpen hU₁ hs₀ with ⟨m, hm⟩
    rcases Metric.isOpen_iff.mp hU₂ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩ ht₀U with ⟨δ, hδ, hball⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (max_lt ht₀.1 (sub_lt_self t₀ (half_pos hδ)))
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (lt_min ht₀.2 (lt_add_of_pos_right t₀ (half_pos hδ)))
    have ha0 : (0 : ℚ) < a := by
      have : (0 : ℝ) < (a : ℝ) := lt_of_le_of_lt (le_max_left _ _) ha1
      exact_mod_cast this
    have hab : a < b := by exact_mod_cast (ha2.trans hb1)
    have hb1' : b < 1 := by
      have : (b : ℝ) < 1 := lt_of_lt_of_le hb2 (min_le_left _ _)
      exact_mod_cast this
    let U0 : Sec := ⟨k, a, b, ha0, hab, hb1'⟩
    let W : Sec := U0.strip (prefixOf s₀ m)
    refine ⟨W, ?_, ?_⟩
    · rw [secSet_strip]
      refine ⟨s₀, mem_cyl_prefixOf s₀ m, t₀, ⟨ha2, hb1⟩, ?_⟩
      unfold secPt U0
      have : uPt s₀ t₀ ⟨le_trans U0.ha_real.le ha2.le, le_trans hb1.le U0.hb_real.le⟩ = Phi^[k] p :=
        Subtype.ext hpeq.symm
      rw [this]; simp
    · rw [secClosure_strip]
      rintro _ ⟨s, hsCyl, t, ht, rfl⟩
      have hsU₁ : s ∈ U₁ := hm hsCyl
      have htIcc : t ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans U0.ha_real.le ht.1, le_trans ht.2 U0.hb_real.le⟩
      have htU₂ : (⟨t, htIcc⟩ : Set.Icc (0 : ℝ) 1) ∈ U₂ := by
        apply hball
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have ha' : t₀ - δ / 2 < (a : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha1
        have hb' : (b : ℝ) < t₀ + δ / 2 := lt_of_lt_of_le hb2 (min_le_right _ _)
        constructor <;> linarith [ht.1, ht.2]
      have hmem' : uPt s t htIcc ∈ (Phi^[k]) '' O := hprod (Set.mk_mem_prod hsU₁ htU₂)
      rcases hmem' with ⟨q, hqO, hqeq⟩
      have : secPt U0 s t ht = q := by
        unfold secPt U0; rw [← hqeq]; simp
      rwa [this]
  · rcases Set.mem_iUnion.mp h with ⟨j, s, t, ht, hpeq⟩
    rw [hpeq] at hk; linarith [py_lowerArch_nonpos j s ht]

/-- Inside a given section `U`, any open neighborhood `O` of `p ∈ secSet U` contains a box
`U.box w a' b'` with `p ∈ secSet (U.box w a' b')`, `secClosure (U.box w a' b') ⊆ O ∩ secSet U`,
and arbitrarily small diameter! -/
lemma exists_box_in_open {U : Sec} {O : Set BH} (hO : IsOpen O) {p : BH}
    (hpU : p ∈ secSet U) (hpO : p ∈ O) :
    ∃ (w : List Bool) (a' b' : ℚ) (ha' : U.a ≤ a') (hab' : a' < b') (hb' : b' ≤ U.b),
      p ∈ secSet (U.box w a' b' ha' hab' hb') ∧
      secClosure (U.box w a' b' ha' hab' hb') ⊆ O ∩ secSet U := by
  rcases hpU with ⟨s₀, t₀, ht₀, rfl⟩
  let f : CantorSeq × Set.Icc (U.a : ℝ) (U.b : ℝ) → BH := fun x => secPt U x.1 x.2.1 x.2.2
  have hpre : IsOpen (f ⁻¹' (O ∩ secSet U)) :=
    (hO.inter (isOpen_secSet U)).preimage (continuous_secPt U)
  have hmem : (s₀, ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩) ∈ f ⁻¹' (O ∩ secSet U) :=
    ⟨hpO, s₀, t₀, ht₀, rfl⟩
  rw [isOpen_prod_iff] at hpre
  rcases hpre s₀ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩ hmem with ⟨U₁, U₂, hU₁, hU₂, hs₀, ht₀U, hprod⟩
  rcases exists_cyl_subset_of_isOpen hU₁ hs₀ with ⟨m, hm⟩
  rcases Metric.isOpen_iff.mp hU₂ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩⟩ ht₀U with ⟨δ, hδ, hball⟩
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (max_lt ht₀.1 (sub_lt_self t₀ (half_pos hδ)))
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (lt_min ht₀.2 (lt_add_of_pos_right t₀ (half_pos hδ)))
  have ha' : U.a ≤ a' := by
    have : (U.a : ℝ) < (a' : ℝ) := lt_of_le_of_lt (le_max_left _ _) ha1
    exact_mod_cast this.le
  have hab' : a' < b' := by exact_mod_cast (ha2.trans hb1)
  have hb' : b' ≤ U.b := by
    have : (b' : ℝ) < (U.b : ℝ) := lt_of_lt_of_le hb2 (min_le_left _ _)
    exact_mod_cast this.le
  refine ⟨prefixOf s₀ m, a', b', ha', hab', hb', ?_, ?_⟩
  · rw [secSet_box]
    exact ⟨s₀, mem_cyl_prefixOf s₀ m, t₀, ⟨ha2, hb1⟩, rfl⟩
  · rw [secClosure_box]
    rintro _ ⟨s, hsCyl, t, ht, rfl⟩
    have hsU₁ : s ∈ U₁ := hm hsCyl
    have htU₂ : (⟨t, ⟨le_trans (by exact_mod_cast ha') ht.1,
        le_trans ht.2 (by exact_mod_cast hb')⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)) ∈ U₂ := by
      apply hball
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have ha'' : t₀ - δ / 2 < (a' : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha1
      have hb'' : (b' : ℝ) < t₀ + δ / 2 := lt_of_lt_of_le hb2 (min_le_right _ _)
      constructor <;> linarith [ht.1, ht.2]
    exact hprod (Set.mk_mem_prod hsU₁ htU₂)

/-- Every composant intersects `secClosure U` in at most countably many fibers, and each intersecting
fiber is completely contained in the composant. -/
lemma secFiberClosure_subset_composant_of_inter {U : Sec} {p : BH} {s : CantorSeq}
    (h : (secFiberClosure U s ∩ composant p).Nonempty) :
    secFiberClosure U s ⊆ composant p := by
  rcases h with ⟨q, ⟨tq, htq, rfl⟩, hqp⟩
  rintro _ ⟨t, ht, rfl⟩
  have hmem : secPt U s t ht ∈ composant (secPt U s tq htq) := by
    rw [mem_composant_iff]
    refine ⟨U.k, s, ?_, ?_⟩
    · refine ⟨tq, ⟨le_trans U.ha_real.le htq.1, le_trans htq.2 U.hb_real.le⟩, ?_⟩
      simp [secPt, uPt]
    · refine ⟨t, ⟨le_trans U.ha_real.le ht.1, le_trans ht.2 U.hb_real.le⟩, ?_⟩
      simp [secPt, uPt]
  exact composant_trans hqp hmem

lemma countable_fibers_meeting_composant (U : Sec) (p : BH) :
    { s : CantorSeq | (secFiberClosure U s ∩ composant p).Nonempty }.Countable := by
  have hcompPhi (k : ℕ) (x y : BH) (h : y ∈ composant x) : (Phi^[k] y) ∈ composant (Phi^[k] x) := by
    rcases mem_composant_iff.mp h with ⟨M, u, hxM, hyM⟩
    rw [mem_composant_iff]
    have hlift (r : ℕ) : ∀ v z, z ∈ upperStrand v → (Phi^[r] z) ∈ upperStrand (psi^[r] v) := by
      induction r with
      | zero => intro v z hz; exact hz
      | succ r ih =>
        intro v z hz
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact Phi_image_upperStrand_subset _ ⟨Phi^[r] z, ih v z hz, rfl⟩
    refine ⟨M, psi^[k] u, ?_, ?_⟩
    · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact hlift k u _ hxM
    · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply]
      exact hlift k u _ hyM
  refine (countable_strands_meeting_composant (Phi^[U.k] p)).mono ?_
  rintro s ⟨q, ⟨t, ht, rfl⟩, hqp⟩
  refine ⟨(Phi^[U.k]) (secPt U s t ht), ?_, hcompPhi U.k p _ hqp⟩
  exact ⟨t, ⟨le_trans U.ha_real.le ht.1, le_trans ht.2 U.hb_real.le⟩, by simp [secPt, uPt]⟩

/-! ### 2. Open Side Regions `sideLeft U` and `sideRight U` -/

/-- Left open side of any section `U`. -/
noncomputable def sideLeft (U : Sec) : Set BH :=
  (Phi.symm^[U.k]) '' sideLeft0 (U.a : ℝ)

/-- Right open side of any section `U`. -/
noncomputable def sideRight (U : Sec) : Set BH :=
  (Phi.symm^[U.k]) '' sideRight0 (U.b : ℝ)

lemma sideLeft_eq_preimage (U : Sec) : sideLeft U = (Phi^[U.k]) ⁻¹' sideLeft0 (U.a : ℝ) := by
  ext p; unfold sideLeft; constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro hp; exact ⟨Phi^[U.k] p, hp, by simp⟩

lemma sideRight_eq_preimage (U : Sec) : sideRight U = (Phi^[U.k]) ⁻¹' sideRight0 (U.b : ℝ) := by
  ext p; unfold sideRight; constructor
  · rintro ⟨q, hq, rfl⟩; simpa using hq
  · intro hp; exact ⟨Phi^[U.k] p, hp, by simp⟩

lemma isOpen_sideLeft (U : Sec) : IsOpen (sideLeft U) := by
  rw [sideLeft_eq_preimage]
  exact (isOpen_sideLeft0 ⟨U.ha_real, U.hab_real.trans U.hb_real⟩).preimage
    (Phi.continuous.iterate U.k)

lemma isOpen_sideRight (U : Sec) : IsOpen (sideRight U) := by
  rw [sideRight_eq_preimage]
  exact (isOpen_sideRight0 ⟨U.ha_real.trans U.hab_real, U.hb_real⟩).preimage
    (Phi.continuous.iterate U.k)

lemma disjoint_sideLeft_sideRight (U : Sec) : Disjoint (sideLeft U) (sideRight U) := by
  rw [sideLeft_eq_preimage, sideRight_eq_preimage, Set.disjoint_left]
  intro p h1 h2
  rcases h1 with ⟨_, ht1⟩ | ⟨hy1, hx1⟩ <;> rcases h2 with ⟨_, ht2⟩ | ⟨hy2, hx2⟩ <;>
    linarith [U.hab_real]

lemma sideLeft_nonempty (U : Sec) : (sideLeft U).Nonempty := by
  refine ⟨(Phi.symm^[U.k]) originBH, originBH, Or.inr ⟨?_, ?_⟩, rfl⟩ <;> simp [originBH]

lemma sideRight_nonempty (U : Sec) : (sideRight U).Nonempty := by
  refine ⟨(Phi.symm^[U.k]) (lPt 0 (fun _ => false) (1 / 2) ⟨by norm_num, by norm_num⟩),
    lPt 0 (fun _ => false) (1 / 2) ⟨by norm_num, by norm_num⟩, Or.inr ⟨?_, ?_⟩, rfl⟩
  · exact py_lowerArch_nonpos 0 _ ⟨by norm_num, by norm_num⟩
  · show (2 / 3 : ℝ) ≤ px (lowerArch 0 (fun _ => false) (1 / 2))
    rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds _ ⟨by norm_num, by norm_num⟩).1

lemma sideLeft_union_sideRight (U : Sec) : sideLeft U ∪ sideRight U = (secClosure U)ᶜ := by
  ext p
  rw [Set.mem_union, sideLeft_eq_preimage, sideRight_eq_preimage, Set.mem_preimage,
    Set.mem_preimage, Set.mem_compl_iff, mem_secClosure_iff]
  constructor
  · rintro (hL | hR) ⟨s, t, ht, heq⟩
    · rcases hL with ⟨hy, hlt⟩ | ⟨hy, _⟩
      · rw [heq, recoverUpperT_upperArch] at hlt; linarith [ht.1]
      · have hpos := (py_upperArch_pos_iff s t).mpr
          ⟨lt_of_lt_of_le U.ha_real ht.1, lt_of_le_of_lt ht.2 U.hb_real⟩
        rw [heq] at hy; linarith
    · rcases hR with ⟨hy, hgt⟩ | ⟨hy, _⟩
      · rw [heq, recoverUpperT_upperArch] at hgt; linarith [ht.2]
      · have hpos := (py_upperArch_pos_iff s t).mpr
          ⟨lt_of_lt_of_le U.ha_real ht.1, lt_of_le_of_lt ht.2 U.hb_real⟩
        rw [heq] at hy; linarith
  · intro hnot
    rcases (Phi^[U.k] p).2 with ⟨s, t, ht, heq⟩ | h
    · by_cases hy : 0 < py ((Phi^[U.k] p).1)
      · have hnotIcc : t ∉ Set.Icc (U.a : ℝ) (U.b : ℝ) := fun hI => hnot ⟨s, t, hI, heq⟩
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnotIcc
        rcases hnotIcc with hlt | hgt
        · left; left; exact ⟨hy, by rw [heq, recoverUpperT_upperArch]; exact hlt⟩
        · right; left; exact ⟨hy, by rw [heq, recoverUpperT_upperArch]; exact hgt⟩
      · have hy0 : py ((Phi^[U.k] p).1) ≤ 0 := not_lt.mp hy
        have ht01 : t = 0 ∨ t = 1 := by
          have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by
            rw [← py_upperArch_pos_iff s, ← heq]; exact hy
          rcases eq_or_lt_of_le ht.1 with rfl | h1
          · exact Or.inl rfl
          · rcases eq_or_lt_of_le ht.2 with rfl | h2
            · exact Or.inr rfl
            · exact (hnotoo ⟨h1, h2⟩).elim
        rcases ht01 with rfl | rfl
        · left; right; exact ⟨hy0, by rw [heq, upperArch_zero, px_pt2]; exact cantorVal_le_one_third s⟩
        · right; right; exact ⟨hy0, by rw [heq, upperArch_one, px_pt2]; linarith [cantorVal_le_one_third s]⟩
    · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, heq⟩
      have hy0 : py ((Phi^[U.k] p).1) ≤ 0 := heq ▸ py_lowerArch_nonpos k s ht
      cases k with
      | zero =>
        right; right
        exact ⟨hy0, by rw [heq, lowerArch_zero_eq]; exact (px_lowerArch1_bounds s ht).1⟩
      | succ m =>
        left; right
        refine ⟨hy0, ?_⟩
        rw [heq]
        have hb := (px_lowerArch_bounds (m + 1) s ht).2
        have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le m))
        exact le_trans hb (one_div_le_one_div_of_le (by norm_num) h3)

/-- Key openness lemma for Lemma 3's one-line `D`: attaching a half-open cylinder box
`Cyl w × [U.a, a')` onto `sideLeft U` yields an OPEN set in `BH`! -/
lemma isOpen_sideLeft_union_halfBox (U : Sec) (w : List Bool) (a' : ℚ)
    (ha' : U.a ≤ a') (hb' : a' ≤ U.b) :
    IsOpen (sideLeft U ∪
      { p | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Ico (U.a : ℝ) (a' : ℝ),
        p = secPt U s t ⟨ht.1, le_trans ht.2.le (by exact_mod_cast hb')⟩ }) := by
  by_cases heq : U.a = a'
  · have hemp : { p : BH | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Ico (U.a : ℝ) (a' : ℝ),
        p = secPt U s t ⟨ht.1, le_trans ht.2.le (by exact_mod_cast hb')⟩ } = ∅ := by
      ext p; simp [heq]
    rw [hemp, Set.union_empty]; exact isOpen_sideLeft U
  · have hlt : U.a < a' := lt_of_le_of_ne ha' heq
    let a0 : ℚ := U.a / 2
    have ha0_pos : 0 < a0 := by dsimp only [a0]; linarith [U.ha]
    have ha0_lt : a0 < a' := by dsimp only [a0]; linarith [U.ha, hlt]
    have ha'_lt : a' < 1 := lt_of_le_of_lt hb' U.hb
    let W : Sec := (Sec.mk U.k a0 a' ha0_pos ha0_lt ha'_lt).strip w
    have hEq : sideLeft U ∪
        { p | ∃ s ∈ Cyl w, ∃ t : ℝ, ∃ ht : t ∈ Set.Ico (U.a : ℝ) (a' : ℝ),
          p = secPt U s t ⟨ht.1, le_trans ht.2.le (by exact_mod_cast hb')⟩ } =
        sideLeft U ∪ secSet W := by
      ext p
      rw [Set.mem_union, Set.mem_union, secSet_strip]
      constructor
      · rintro (hL | ⟨s, hsw, t, ht, rfl⟩)
        · exact Or.inl hL
        · right
          have htW : t ∈ Set.Ioo (a0 : ℝ) (a' : ℝ) :=
            ⟨by dsimp only [a0]; push_cast; linarith [U.ha_real, ht.1], ht.2⟩
          exact ⟨s, hsw, t, htW, rfl⟩
      · rintro (hL | ⟨s, hsw, t, ht, rfl⟩)
        · exact Or.inl hL
        · by_cases hta : t < (U.a : ℝ)
          · left
            rw [sideLeft_eq_preimage, Set.mem_preimage]
            left
            have hpy : 0 < py (upperArch s t) :=
              (py_upperArch_pos_iff s t).mpr ⟨lt_trans (by exact_mod_cast ha0_pos) ht.1,
                lt_trans ht.2 (by exact_mod_cast ha'_lt)⟩
            simpa [secPt, uPt, recoverUpperT_upperArch] using And.intro hpy hta
          · right
            exact ⟨s, hsw, t, ⟨not_lt.mp hta, ht.2⟩, rfl⟩
    rw [hEq]
    exact (isOpen_sideLeft U).union (isOpen_secSet W)

/-- Right-side open box extension for Lemma 3's `p ∉ closure D` argument:
for any `b' ∈ [U.a, U.b]`, `Cyl w × (b', (U.b + 1) / 2)` is an open set in `BH`! -/
def rightOpenBox (U : Sec) (w : List Bool) (b' : ℚ) (ha' : U.a ≤ b') (hb' : b' ≤ U.b) : Sec :=
  let b1 : ℚ := (U.b + 1) / 2
  have hb'_pos : 0 < b' := lt_of_lt_of_le U.ha ha'
  have hlt : b' < b1 := by dsimp only [b1]; linarith [U.hb, hb']
  have hb1 : b1 < 1 := by dsimp only [b1]; linarith [U.hb]
  (Sec.mk U.k b' b1 hb'_pos hlt hb1).strip w

/-! ### 3. Separating Sets and `InG S U` ($U \in G(S)$) -/

/-- A closed set `S ⊆ BH` is a *separating set* if `Sᶜ` splits into two nonempty disjoint open sets. -/
def IsSeparating (S : Set BH) : Prop :=
  IsClosed S ∧ ∃ D E : Set BH, IsOpen D ∧ IsOpen E ∧ D.Nonempty ∧ E.Nonempty ∧
    Disjoint D E ∧ Sᶜ = D ∪ E

/-- Rudin's `U ∈ G(S)`: `S` misses both ends of `U`, and `secSet U \ S` splits into two disjoint
open sets `A, B` whose closures contain `secEnd0 U` and `secEnd1 U`, respectively. -/
def InG (S : Set BH) (U : Sec) : Prop :=
  Disjoint S (secEnds U) ∧
  ∃ A B : Set BH, IsOpen A ∧ IsOpen B ∧ Disjoint A B ∧
    secSet U \ S = A ∪ B ∧ secEnd0 U ⊆ closure A ∧ secEnd1 U ⊆ closure B

/-- Collar lemma for `InG S U`: if `S` is closed and `U ∈ G(S)` with separation `(A, B)`, then
there exists `δ > 0` such that `Cyl [] × (a, a + δ) ⊆ A` and `Cyl [] × (b - δ, b) ⊆ B`. -/
lemma inG_collar {S : Set BH} {U : Sec} {A B : Set BH}
    (hS : IsClosed S) (hdisjEnds : Disjoint S (secEnds U))
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hcov : secSet U \ S = A ∪ B) (h0 : secEnd0 U ⊆ closure A) (h1 : secEnd1 U ⊆ closure B) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (hδmid : (U.a : ℝ) + δ < U.b - δ),
      (∀ s : CantorSeq, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (U.a : ℝ) (U.a + δ),
        secPt U s t ⟨ht.1.le, le_trans ht.2.le (by linarith)⟩ ∈ A) ∧
      (∀ s : CantorSeq, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ),
        secPt U s t ⟨le_trans (by linarith) ht.1.le, ht.2.le⟩ ∈ B) := by
  -- For each `s₀`, `(s₀, a) ∉ S`, so there is a cylinder `Cyl w ∋ s₀` and `δ_s > 0` with `Cyl w × [a, a + δ_s] ∩ S = ∅`!
  have hloc0 : ∀ s₀ : CantorSeq, ∃ (w : List Bool) (δ : ℝ),
      s₀ ∈ Cyl w ∧ ∃ (_hδ : 0 < δ) (_hδb : (U.a : ℝ) + δ < U.b),
      ∀ s ∈ Cyl w, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo (U.a : ℝ) (U.a + δ),
        secPt U s t ⟨ht.1.le, le_trans ht.2.le (by linarith)⟩ ∈ A := by
    intro s₀
    have hp0 : secPt U s₀ U.a ⟨le_rfl, U.hab_real.le⟩ ∈ Sᶜ :=
      fun h => Set.disjoint_left.mp hdisjEnds h (Or.inl ⟨s₀, rfl⟩)
    let f : CantorSeq × Set.Icc (U.a : ℝ) (U.b : ℝ) → BH := fun x => secPt U x.1 x.2.1 x.2.2
    have hpre : IsOpen (f ⁻¹' Sᶜ) := hS.isOpen_compl.preimage (continuous_secPt U)
    rw [isOpen_prod_iff] at hpre
    rcases hpre s₀ ⟨U.a, ⟨le_rfl, U.hab_real.le⟩⟩ hp0 with ⟨U₁, U₂, hU₁, hU₂, hs₀, haU₂, hprod⟩
    rcases exists_cyl_subset_of_isOpen hU₁ hs₀ with ⟨m, hm⟩
    rcases Metric.isOpen_iff.mp hU₂ ⟨U.a, ⟨le_rfl, U.hab_real.le⟩⟩ haU₂ with ⟨r, hr, hball⟩
    let δ := min (r / 2) (((U.b : ℝ) - U.a) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith [U.hab_real])
    have hδb : (U.a : ℝ) + δ < U.b := by
      linarith [min_le_right (r / 2) (((U.b : ℝ) - U.a) / 2), U.hab_real]
    refine ⟨prefixOf s₀ m, δ, mem_cyl_prefixOf s₀ m, hδ, hδb, ?_⟩
    intro s hsCyl t ht
    -- Every point of `{s} × (a, a + δ)` misses `S`, so lies in `A ∪ B`!
    have hmiss : ∀ t' : ℝ, ∀ ht' : t' ∈ Set.Ioo (U.a : ℝ) (U.a + δ),
        secPt U s t' ⟨ht'.1.le, le_trans ht'.2.le hδb.le⟩ ∈ A ∪ B := by
      intro t' ht'
      rw [← hcov]
      refine ⟨⟨s, t', ⟨ht'.1, lt_trans ht'.2 hδb⟩, rfl⟩, ?_⟩
      have ht'U₂ : (⟨t', ⟨ht'.1.le, le_trans ht'.2.le hδb.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)) ∈ U₂ := by
        apply hball; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith [ht'.1])]
        linarith [ht'.2, min_le_left (r / 2) (((U.b : ℝ) - U.a) / 2)]
      exact hprod (Set.mk_mem_prod (hm hsCyl) ht'U₂)
    -- Since `(a, a + δ)` is connected, `{s} × (a, a + δ)` lies entirely in `A` or entirely in `B`!
    let γ : Set.Ioo (U.a : ℝ) (U.a + δ) → BH :=
      fun x => secPt U s x.1 ⟨x.2.1.le, le_trans x.2.2.le hδb.le⟩
    have hγcont : Continuous γ :=
      (continuous_secPt U).comp (continuous_const.prodMk
        (continuous_subtype_val.subtype_mk fun x => ⟨x.2.1.le, le_trans x.2.2.le hδb.le⟩))
    have hconn : IsPreconnected (Set.range γ) := by
      have hIoo : IsConnected (Set.Ioo (U.a : ℝ) (U.a + δ)) :=
        ⟨⟨U.a + δ / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
      have h1 : IsPreconnected (Set.univ : Set (Set.Ioo (U.a : ℝ) (U.a + δ))) := by
        have := isConnected_iff_connectedSpace.mp hIoo
        exact isPreconnected_univ
      simpa [Set.image_univ] using h1.image γ hγcont.continuousOn
    have hsub : Set.range γ ⊆ A ∪ B := by
      rintro _ ⟨⟨t', ht'⟩, rfl⟩; exact hmiss t' ht'
    rcases isPreconnected_subset_left_or_right hconn hA hB hAB hsub with hγA | hγB
    · exact hγA ⟨⟨t, ht⟩, rfl⟩
    · exfalso
      -- If `{s} × (a, a + δ) ⊆ B`, then since `B` is open, a small cylinder `Cyl w' ∋ s` has
      -- `(s', a + δ/2) ∈ B`, hence the WHOLE `Cyl w' × (a, a + δ) ⊆ B`, so `(s, a) ∉ closure A`!
      let mid : ℝ := U.a + δ / 2
      have hmid : mid ∈ Set.Ioo (U.a : ℝ) (U.a + δ) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      have hmidB : secPt U s mid ⟨hmid.1.le, le_trans hmid.2.le hδb.le⟩ ∈ B := hγB ⟨⟨mid, hmid⟩, rfl⟩
      have hBpre : IsOpen { s' : CantorSeq |
          secPt U s' mid ⟨hmid.1.le, le_trans hmid.2.le hδb.le⟩ ∈ B } :=
        hB.preimage (continuous_secPt_left U mid ⟨hmid.1.le, le_trans hmid.2.le hδb.le⟩)
      rcases exists_cyl_subset_of_isOpen hBpre hmidB with ⟨n, hn⟩
      let w' := prefixOf s (max m n)
      have hw'_m : Cyl w' ⊆ Cyl (prefixOf s₀ m) := by
        intro s' hs' i
        have hi : i.1 < m := by simpa using i.2
        have h1 := hs' ⟨i.1, by simp [w']; omega⟩
        have h2 := hsCyl ⟨i.1, i.2⟩
        rw [prefixOf_getElem] at h1
        exact h1.trans h2
      have hw'_n : Cyl w' ⊆ Cyl (prefixOf s n) := by
        intro s' hs' i
        have hi : i.1 < n := by simpa using i.2
        have h1 := hs' ⟨i.1, by simp [w']; omega⟩
        rw [prefixOf_getElem] at h1
        rw [prefixOf_getElem]; exact h1
      -- Build an open neighborhood of `(s, a)` in `BH` disjoint from `A`!
      obtain ⟨b', hb'1, hb'lt⟩ := exists_rat_btwn (show (U.a : ℝ) < U.a + δ by linarith)
      have hb'gt : U.a < b' := by exact_mod_cast hb'1
      have hb'le : b' ≤ U.b := by exact_mod_cast (hb'lt.trans hδb).le
      let Nopen := sideLeft U ∪
        { q : BH | ∃ s' ∈ Cyl w', ∃ t' : ℝ, ∃ ht' : t' ∈ Set.Ico (U.a : ℝ) (b' : ℝ),
          q = secPt U s' t' ⟨ht'.1, le_trans ht'.2.le (by exact_mod_cast hb'le)⟩ }
      have hNopen : IsOpen Nopen := isOpen_sideLeft_union_halfBox U w' b' hb'gt.le hb'le
      have hpN : secPt U s U.a ⟨le_rfl, U.hab_real.le⟩ ∈ Nopen :=
        Or.inr ⟨s, mem_cyl_prefixOf s _, U.a, ⟨le_rfl, by exact_mod_cast hb'gt⟩, rfl⟩
      have hclA : secPt U s U.a ⟨le_rfl, U.hab_real.le⟩ ∈ closure A := h0 ⟨s, rfl⟩
      rcases mem_closure_iff.mp hclA Nopen hNopen hpN with ⟨q, hqN, hqA⟩
      have hqU : q ∈ secSet U := ((Set.ext_iff.mp hcov q).mpr (Or.inl hqA)).1
      rcases hqN with hqL | ⟨s', hs'w', t', ht', rfl⟩
      · have hdisj : Disjoint (sideLeft U) (secSet U) := by
          rw [Set.disjoint_left]
          intro x hxL hxU
          have hcomp : x ∈ (secClosure U)ᶜ := sideLeft_union_sideRight U ▸ Or.inl hxL
          exact hcomp (secSet_subset_secClosure U hxU)
        exact Set.disjoint_left.mp hdisj hqL hqU
      · -- `q = secPt U s' t'` lies in `secSet U`, so `t' > U.a`, hence `t' ∈ (U.a, U.a + δ)`!
        have ht'gt : (U.a : ℝ) < t' := by
          rcases hqU with ⟨s'', t'', ht'', heq⟩
          exact (secPt_injective U heq).2 ▸ ht''.1
        -- On fiber `s' ∈ Cyl w'`, `(s', mid) ∈ B` AND `(s', t') ∈ A` — contradicts connectedness of `(a, a + δ)`!
        let γ' : Set.Ioo (U.a : ℝ) (U.a + δ) → BH :=
          fun x => secPt U s' x.1 ⟨x.2.1.le, le_trans x.2.2.le hδb.le⟩
        have hγ'cont : Continuous γ' :=
          (continuous_secPt U).comp (continuous_const.prodMk
            (continuous_subtype_val.subtype_mk fun x => ⟨x.2.1.le, le_trans x.2.2.le hδb.le⟩))
        have hconn' : IsPreconnected (Set.range γ') := by
          have hIoo : IsConnected (Set.Ioo (U.a : ℝ) (U.a + δ)) :=
            ⟨⟨U.a + δ / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
          have h1 : IsPreconnected (Set.univ : Set (Set.Ioo (U.a : ℝ) (U.a + δ))) := by
            have := isConnected_iff_connectedSpace.mp hIoo
            exact isPreconnected_univ
          simpa [Set.image_univ] using h1.image γ' hγ'cont.continuousOn
        have hsub' : Set.range γ' ⊆ A ∪ B := by
          rintro _ ⟨⟨r', hr'⟩, rfl⟩
          rw [← hcov]
          refine ⟨⟨s', r', ⟨hr'.1, lt_trans hr'.2 hδb⟩, rfl⟩, ?_⟩
          have hr'U₂ : (⟨r', ⟨hr'.1.le, le_trans hr'.2.le hδb.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)) ∈ U₂ := by
            apply hball; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith [hr'.1])]
            linarith [hr'.2, min_le_left (r / 2) (((U.b : ℝ) - U.a) / 2)]
          exact hprod (Set.mk_mem_prod (hm (hw'_m hs'w')) hr'U₂)
        rcases isPreconnected_subset_left_or_right hconn' hA hB hAB hsub' with hA' | hB'
        · exact Set.disjoint_left.mp hAB (hA' ⟨⟨mid, hmid⟩, rfl⟩) (hn (hw'_n hs'w'))
        · exact Set.disjoint_left.mp hAB hqA (hB' ⟨⟨t', ⟨ht'gt, lt_trans ht'.2 hb'lt⟩⟩, rfl⟩)
  -- Compactness of `CantorSeq` gives a uniform `δ₀ > 0` for the left end!
  choose w0 δ0 hw0 hδ0_pos hδ0_lt hA0 using hloc0
  have hcov0 : (Set.univ : Set CantorSeq) ⊆ ⋃ s₀, Cyl (w0 s₀) := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, hw0 s⟩
  rcases isCompact_univ.elim_finite_subcover (fun s₀ => Cyl (w0 s₀)) (fun s₀ => isOpen_cyl _) hcov0
    with ⟨F0, hF0⟩
  have hF0ne : F0.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hF0 (Set.mem_univ (fun _ => false))
    simp [hemp] at this
  let δL : ℝ := F0.inf' hF0ne δ0
  have hδL_pos : 0 < δL := (Finset.lt_inf'_iff hF0ne).mpr fun s _ => hδ0_pos s
  -- Symmetrically for the right end `secEnd1 U`!
  have hloc1 : ∀ s₀ : CantorSeq, ∃ (w : List Bool) (δ : ℝ),
      s₀ ∈ Cyl w ∧ ∃ (_hδ : 0 < δ) (_hδa : (U.a : ℝ) < U.b - δ),
      ∀ s ∈ Cyl w, ∀ t : ℝ, ∀ ht : t ∈ Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ),
        secPt U s t ⟨le_trans (by linarith) ht.1.le, ht.2.le⟩ ∈ B := by
    intro s₀
    have hp1 : secPt U s₀ U.b ⟨U.hab_real.le, le_rfl⟩ ∈ Sᶜ :=
      fun h => Set.disjoint_left.mp hdisjEnds h (Or.inr ⟨s₀, rfl⟩)
    let f : CantorSeq × Set.Icc (U.a : ℝ) (U.b : ℝ) → BH := fun x => secPt U x.1 x.2.1 x.2.2
    have hpre : IsOpen (f ⁻¹' Sᶜ) := hS.isOpen_compl.preimage (continuous_secPt U)
    rw [isOpen_prod_iff] at hpre
    rcases hpre s₀ ⟨U.b, ⟨U.hab_real.le, le_rfl⟩⟩ hp1 with ⟨U₁, U₂, hU₁, hU₂, hs₀, hbU₂, hprod⟩
    rcases exists_cyl_subset_of_isOpen hU₁ hs₀ with ⟨m, hm⟩
    rcases Metric.isOpen_iff.mp hU₂ ⟨U.b, ⟨U.hab_real.le, le_rfl⟩⟩ hbU₂ with ⟨r, hr, hball⟩
    let δ := min (r / 2) (((U.b : ℝ) - U.a) / 2)
    have hδ : 0 < δ := lt_min (by linarith) (by linarith [U.hab_real])
    have hδa : (U.a : ℝ) < U.b - δ := by
      linarith [min_le_right (r / 2) (((U.b : ℝ) - U.a) / 2), U.hab_real]
    refine ⟨prefixOf s₀ m, δ, mem_cyl_prefixOf s₀ m, hδ, hδa, ?_⟩
    intro s hsCyl t ht
    have hmiss : ∀ t' : ℝ, ∀ ht' : t' ∈ Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ),
        secPt U s t' ⟨le_trans hδa.le ht'.1.le, ht'.2.le⟩ ∈ A ∪ B := by
      intro t' ht'
      rw [← hcov]
      refine ⟨⟨s, t', ⟨lt_trans hδa ht'.1, ht'.2⟩, rfl⟩, ?_⟩
      have ht'U₂ : (⟨t', ⟨le_trans hδa.le ht'.1.le, ht'.2.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)) ∈ U₂ := by
        apply hball; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith [ht'.2])]
        linarith [ht'.1, min_le_left (r / 2) (((U.b : ℝ) - U.a) / 2)]
      exact hprod (Set.mk_mem_prod (hm hsCyl) ht'U₂)
    let γ : Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ) → BH :=
      fun x => secPt U s x.1 ⟨le_trans hδa.le x.2.1.le, x.2.2.le⟩
    have hγcont : Continuous γ :=
      (continuous_secPt U).comp (continuous_const.prodMk
        (continuous_subtype_val.subtype_mk fun x => ⟨le_trans hδa.le x.2.1.le, x.2.2.le⟩))
    have hconn : IsPreconnected (Set.range γ) := by
      have hIoo : IsConnected (Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ)) :=
        ⟨⟨U.b - δ / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
      have h1 : IsPreconnected (Set.univ : Set (Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ))) := by
        have := isConnected_iff_connectedSpace.mp hIoo
        exact isPreconnected_univ
      simpa [Set.image_univ] using h1.image γ hγcont.continuousOn
    have hsub : Set.range γ ⊆ A ∪ B := by
      rintro _ ⟨⟨t', ht'⟩, rfl⟩; exact hmiss t' ht'
    rcases isPreconnected_subset_left_or_right hconn hA hB hAB hsub with hγA | hγB
    · exfalso
      let mid : ℝ := U.b - δ / 2
      have hmid : mid ∈ Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ) :=
        ⟨by dsimp only [mid]; linarith, by dsimp only [mid]; linarith⟩
      have hmidA : secPt U s mid ⟨le_trans hδa.le hmid.1.le, hmid.2.le⟩ ∈ A := hγA ⟨⟨mid, hmid⟩, rfl⟩
      have hApre : IsOpen { s' : CantorSeq |
          secPt U s' mid ⟨le_trans hδa.le hmid.1.le, hmid.2.le⟩ ∈ A } :=
        hA.preimage (continuous_secPt_left U mid ⟨le_trans hδa.le hmid.1.le, hmid.2.le⟩)
      rcases exists_cyl_subset_of_isOpen hApre hmidA with ⟨n, hn⟩
      let w' := prefixOf s (max m n)
      have hw'_m : Cyl w' ⊆ Cyl (prefixOf s₀ m) := by
        intro s' hs' i
        have hi : i.1 < m := by simpa using i.2
        have h1 := hs' ⟨i.1, by simp [w']; omega⟩
        have h2 := hsCyl ⟨i.1, i.2⟩
        rw [prefixOf_getElem] at h1; exact h1.trans h2
      have hw'_n : Cyl w' ⊆ Cyl (prefixOf s n) := by
        intro s' hs' i
        have hi : i.1 < n := by simpa using i.2
        have h1 := hs' ⟨i.1, by simp [w']; omega⟩
        rw [prefixOf_getElem] at h1; rw [prefixOf_getElem]; exact h1
      obtain ⟨a', ha'gt, ha'2⟩ := exists_rat_btwn (show (U.b : ℝ) - δ < U.b by linarith)
      have ha'lt : a' < U.b := by exact_mod_cast ha'2
      have ha'ge : U.a ≤ a' := by exact_mod_cast (hδa.trans ha'gt).le
      let Wright := rightOpenBox U w' a' ha'ge ha'lt.le
      have hNopen : IsOpen (secSet Wright) := isOpen_secSet Wright
      have hpN : secPt U s U.b ⟨U.hab_real.le, le_rfl⟩ ∈ secSet Wright := by
        unfold Wright rightOpenBox
        rw [secSet_strip]
        refine ⟨s, mem_cyl_prefixOf s _, U.b, ⟨by exact_mod_cast ha'lt, ?_⟩, rfl⟩
        push_cast; linarith [U.hb_real]
      have hclB : secPt U s U.b ⟨U.hab_real.le, le_rfl⟩ ∈ closure B := h1 ⟨s, rfl⟩
      rcases mem_closure_iff.mp hclB (secSet Wright) hNopen hpN with ⟨q, hqN, hqB⟩
      have hqU : q ∈ secSet U := ((Set.ext_iff.mp hcov q).mpr (Or.inr hqB)).1
      unfold Wright rightOpenBox at hqN
      rw [secSet_strip] at hqN
      rcases hqN with ⟨s', hs'w', t', ht', rfl⟩
      have ht'lt : t' < (U.b : ℝ) := by
        rcases hqU with ⟨s'', t'', ht'', heq⟩
        have h1' : (Phi^[U.k]) (secPt (Sec.mk U.k a' ((U.b + 1) / 2) _ _ _) s' t' _) =
            (Phi^[U.k]) (secPt U s'' t'' _) := congrArg (Phi^[U.k]) heq
        have h2' : upperArch s' t' = upperArch s'' t'' := by simpa [secPt, uPt] using congrArg Subtype.val h1'
        exact (upperArch_injective h2').2 ▸ ht''.2
      have ht'mem : t' ∈ Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ) := ⟨lt_trans ha'gt ht'.1, ht'lt⟩
      let γ' : Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ) → BH :=
        fun x => secPt U s' x.1 ⟨le_trans hδa.le x.2.1.le, x.2.2.le⟩
      have hγ'cont : Continuous γ' :=
        (continuous_secPt U).comp (continuous_const.prodMk
          (continuous_subtype_val.subtype_mk fun x => ⟨le_trans hδa.le x.2.1.le, x.2.2.le⟩))
      have hconn' : IsPreconnected (Set.range γ') := by
        have hIoo : IsConnected (Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ)) :=
          ⟨⟨U.b - δ / 2, by linarith, by linarith⟩, isPreconnected_Ioo⟩
        have h1' : IsPreconnected (Set.univ : Set (Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ))) := by
          have := isConnected_iff_connectedSpace.mp hIoo
          exact isPreconnected_univ
        simpa [Set.image_univ] using h1'.image γ' hγ'cont.continuousOn
      have hsub' : Set.range γ' ⊆ A ∪ B := by
        rintro _ ⟨⟨r', hr'⟩, rfl⟩
        rw [← hcov]
        refine ⟨⟨s', r', ⟨lt_trans hδa hr'.1, hr'.2⟩, rfl⟩, ?_⟩
        have hr'U₂ : (⟨r', ⟨le_trans hδa.le hr'.1.le, hr'.2.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ)) ∈ U₂ := by
          apply hball; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith [hr'.2])]
          linarith [hr'.1, min_le_left (r / 2) (((U.b : ℝ) - U.a) / 2)]
        exact hprod (Set.mk_mem_prod (hm (hw'_m hs'w')) hr'U₂)
      rcases isPreconnected_subset_left_or_right hconn' hA hB hAB hsub' with hA' | hB'
      · exact Set.disjoint_left.mp hAB (hA' ⟨⟨t', ht'mem⟩, rfl⟩) hqB
      · exact Set.disjoint_left.mp hAB (hn (hw'_n hs'w')) (hB' ⟨⟨mid, hmid⟩, rfl⟩)
    · exact hγB ⟨⟨t, ht⟩, rfl⟩
  choose w1 δ1 hw1 hδ1_pos hδ1_lt hB1 using hloc1
  have hcov1 : (Set.univ : Set CantorSeq) ⊆ ⋃ s₀, Cyl (w1 s₀) := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, hw1 s⟩
  rcases isCompact_univ.elim_finite_subcover (fun s₀ => Cyl (w1 s₀)) (fun s₀ => isOpen_cyl _) hcov1
    with ⟨F1, hF1⟩
  have hF1ne : F1.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have := hF1 (Set.mem_univ (fun _ => false))
    simp [hemp] at this
  let δR : ℝ := F1.inf' hF1ne δ1
  have hδR_pos : 0 < δR := (Finset.lt_inf'_iff hF1ne).mpr fun s _ => hδ1_pos s
  let δ : ℝ := min (min δL δR) (((U.b : ℝ) - U.a) / 4)
  have hδ : 0 < δ := lt_min (lt_min hδL_pos hδR_pos) (by linarith [U.hab_real])
  have hδmid : (U.a : ℝ) + δ < U.b - δ := by
    linarith [min_le_right (min δL δR) (((U.b : ℝ) - U.a) / 4), U.hab_real]
  refine ⟨δ, hδ, hδmid, ?_, ?_⟩
  · intro s t ht
    rcases Set.mem_iUnion₂.mp (hF0 (Set.mem_univ s)) with ⟨s₀, hs₀F, hsCyl⟩
    have hle : δ ≤ δ0 s₀ :=
      le_trans (min_le_left _ _) (le_trans (min_le_left _ _) (Finset.inf'_le _ hs₀F))
    exact hA0 s₀ s hsCyl t ⟨ht.1, lt_of_lt_of_le ht.2 (by linarith)⟩
  · intro s t ht
    rcases Set.mem_iUnion₂.mp (hF1 (Set.mem_univ s)) with ⟨s₀, hs₀F, hsCyl⟩
    have hle : δ ≤ δ1 s₀ :=
      le_trans (min_le_left _ _) (le_trans (min_le_right _ _) (Finset.inf'_le _ hs₀F))
    exact hB1 s₀ s hsCyl t ⟨lt_of_le_of_lt (by linarith) ht.1, ht.2⟩

/-- If `U ∈ G(S)`, then `S ∩ secSet U = S ∩ secClosure U` and is nonempty! -/
lemma inG_inter_secClosure_eq {S : Set BH} {U : Sec} (h : InG S U) :
    S ∩ secClosure U = S ∩ secSet U := by
  ext p
  constructor
  · rintro ⟨hpS, hpC⟩
    refine ⟨hpS, ?_⟩
    by_contra hpNot
    have hpEnd : p ∈ secEnds U := secClosure_diff_secSet U ▸ ⟨hpC, hpNot⟩
    exact Set.disjoint_left.mp h.1 hpS hpEnd
  · rintro ⟨hpS, hpU⟩; exact ⟨hpS, secSet_subset_secClosure U hpU⟩

lemma inG_inter_nonempty {S : Set BH} {U : Sec} (hS : IsClosed S) (h : InG S U) :
    (S ∩ secSet U).Nonempty := by
  rcases h with ⟨hdisj, A, B, hA, hB, hAB, hcov, h0, h1⟩
  rcases inG_collar hS hdisj hA hB hAB hcov h0 h1 with ⟨δ, hδ, hδmid, hAcol, hBcol⟩
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  let s : CantorSeq := fun _ => false
  let γ : Set.Ioo (U.a : ℝ) (U.b : ℝ) → BH := fun x => secPt U s x.1 ⟨x.2.1.le, x.2.2.le⟩
  have hγcont : Continuous γ :=
    (continuous_secPt U).comp (continuous_const.prodMk
      (continuous_subtype_val.subtype_mk fun x => ⟨x.2.1.le, x.2.2.le⟩))
  have hconn : IsPreconnected (Set.range γ) := by
    have hIoo : IsConnected (Set.Ioo (U.a : ℝ) (U.b : ℝ)) :=
      ⟨⟨((U.a : ℝ) + U.b) / 2, by linarith [U.hab_real], by linarith [U.hab_real]⟩, isPreconnected_Ioo⟩
    have h1' : IsPreconnected (Set.univ : Set (Set.Ioo (U.a : ℝ) (U.b : ℝ))) := by
      have := isConnected_iff_connectedSpace.mp hIoo; exact isPreconnected_univ
    simpa [Set.image_univ] using h1'.image γ hγcont.continuousOn
  have hsub : Set.range γ ⊆ A ∪ B := by
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    rw [← hcov]
    refine ⟨⟨s, t, ht, rfl⟩, fun hS' => ?_⟩
    have : secPt U s t ⟨ht.1.le, ht.2.le⟩ ∈ S ∩ secSet U := ⟨hS', s, t, ht, rfl⟩
    rw [hemp] at this; exact this
  have hL : γ ⟨U.a + δ / 2, ⟨by linarith, by linarith⟩⟩ ∈ A :=
    hAcol s (U.a + δ / 2) ⟨by linarith, by linarith⟩
  have hR : γ ⟨U.b - δ / 2, ⟨by linarith, by linarith⟩⟩ ∈ B :=
    hBcol s (U.b - δ / 2) ⟨by linarith, by linarith⟩
  rcases isPreconnected_subset_left_or_right hconn hA hB hAB hsub with hγA | hγB
  · exact Set.disjoint_left.mp hAB (hγA ⟨_, rfl⟩) hR
  · exact Set.disjoint_left.mp hAB hL (hγB ⟨_, rfl⟩)

/-- **Rudin 1.5(c)**: Every strip of a section in `G(S)` belongs to `G(S)`. -/
lemma inG_strip {S : Set BH} {U : Sec} (hS : IsClosed S) (h : InG S U) (w : List Bool) :
    InG S (U.strip w) := by
  rcases h with ⟨hdisj, A, B, hA, hB, hAB, hcov, h0, h1⟩
  rcases inG_collar hS hdisj hA hB hAB hcov h0 h1 with ⟨δ, hδ, hδmid, hAcol, hBcol⟩
  have hdisj' : Disjoint S (secEnds (U.strip w)) :=
    hdisj.mono_right (secEnds_strip_subset U w)
  have hclA0 : { p : BH | ∃ s ∈ Cyl w, p = secPt U s U.a ⟨le_rfl, U.hab_real.le⟩ } ⊆
      closure (A ∩ secSet (U.strip w)) := by
    rintro _ ⟨s, hsw, rfl⟩
    rw [mem_closure_iff]
    intro O hO hpO
    have hcont : Continuous (fun r : Set.Icc (U.a : ℝ) (U.b : ℝ) => secPt U s r.1 r.2) :=
      (continuous_secPt U).comp (continuous_const.prodMk continuous_id)
    rcases Metric.isOpen_iff.mp (hO.preimage hcont) ⟨U.a, ⟨le_rfl, U.hab_real.le⟩⟩ hpO
      with ⟨ε, hε, hball⟩
    let t := (U.a : ℝ) + min (ε / 2) (δ / 2)
    have htA : t ∈ Set.Ioo (U.a : ℝ) (U.a + δ) :=
      ⟨by linarith [lt_min (half_pos hε) (half_pos hδ)],
       by linarith [min_le_right (ε / 2) (δ / 2)]⟩
    have htU : t ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ) := ⟨htA.1, lt_trans htA.2 (by linarith)⟩
    have hdist : dist (⟨t, ⟨htU.1.le, htU.2.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ))
        ⟨U.a, ⟨le_rfl, U.hab_real.le⟩⟩ < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, show t - U.a = min (ε / 2) (δ / 2) by ring,
        abs_of_pos (lt_min (half_pos hε) (half_pos hδ))]
      linarith [min_le_left (ε / 2) (δ / 2)]
    exact ⟨secPt U s t ⟨htU.1.le, htU.2.le⟩, hball hdist, hAcol s t htA,
      secSet_strip U w ▸ ⟨s, hsw, t, htU, rfl⟩⟩
  have hclB1 : { p : BH | ∃ s ∈ Cyl w, p = secPt U s U.b ⟨U.hab_real.le, le_rfl⟩ } ⊆
      closure (B ∩ secSet (U.strip w)) := by
    rintro _ ⟨s, hsw, rfl⟩
    rw [mem_closure_iff]
    intro O hO hpO
    have hcont : Continuous (fun r : Set.Icc (U.a : ℝ) (U.b : ℝ) => secPt U s r.1 r.2) :=
      (continuous_secPt U).comp (continuous_const.prodMk continuous_id)
    rcases Metric.isOpen_iff.mp (hO.preimage hcont) ⟨U.b, ⟨U.hab_real.le, le_rfl⟩⟩ hpO
      with ⟨ε, hε, hball⟩
    let t := (U.b : ℝ) - min (ε / 2) (δ / 2)
    have htB : t ∈ Set.Ioo ((U.b : ℝ) - δ) (U.b : ℝ) :=
      ⟨by linarith [min_le_right (ε / 2) (δ / 2)],
       by linarith [lt_min (half_pos hε) (half_pos hδ)]⟩
    have htU : t ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ) := ⟨lt_trans (by linarith) htB.1, htB.2⟩
    have hdist : dist (⟨t, ⟨htU.1.le, htU.2.le⟩⟩ : Set.Icc (U.a : ℝ) (U.b : ℝ))
        ⟨U.b, ⟨U.hab_real.le, le_rfl⟩⟩ < ε := by
      rw [Subtype.dist_eq, Real.dist_eq, show t - U.b = -min (ε / 2) (δ / 2) by ring,
        abs_neg, abs_of_pos (lt_min (half_pos hε) (half_pos hδ))]
      linarith [min_le_left (ε / 2) (δ / 2)]
    exact ⟨secPt U s t ⟨htU.1.le, htU.2.le⟩, hball hdist, hBcol s t htB,
      secSet_strip U w ▸ ⟨s, hsw, t, htU, rfl⟩⟩
  have hcov' : secSet (U.strip w) \ S = (A ∩ secSet (U.strip w)) ∪ (B ∩ secSet (U.strip w)) := by
    ext p
    have hsub := secSet_strip_subset U w
    constructor
    · rintro ⟨hpW, hpS⟩
      rcases (Set.ext_iff.mp hcov p).mp ⟨hsub hpW, hpS⟩ with hpA | hpB
      · exact Or.inl ⟨hpA, hpW⟩
      · exact Or.inr ⟨hpB, hpW⟩
    · rintro (⟨hpA, hpW⟩ | ⟨hpB, hpW⟩)
      · exact ⟨hpW, (hcov.symm ▸ Set.mem_union_left B hpA).2⟩
      · exact ⟨hpW, (hcov.symm ▸ Set.mem_union_right A hpB).2⟩
  rcases secEnds_strip_cases U w with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
  · refine ⟨hdisj', A ∩ secSet (U.strip w), B ∩ secSet (U.strip w),
      hA.inter (isOpen_secSet _), hB.inter (isOpen_secSet _),
      hAB.mono Set.inter_subset_left Set.inter_subset_left, hcov', ?_, ?_⟩
    · rw [hE0]; exact hclA0
    · rw [hE1]; exact hclB1
  · refine ⟨hdisj', B ∩ secSet (U.strip w), A ∩ secSet (U.strip w),
      hB.inter (isOpen_secSet _), hA.inter (isOpen_secSet _),
      hAB.symm.mono Set.inter_subset_left Set.inter_subset_left,
      by rw [Set.union_comm]; exact hcov', ?_, ?_⟩
    · rw [hE0]; exact hclB1
    · rw [hE1]; exact hclA0

/-- **Rudin 1.5(a)**: Every separating set `S` has nonempty `G(S)`. -/
theorem exists_inG_of_isSeparating {S : Set BH} (hS : IsSeparating S) :
    ∃ U : Sec, InG S U := by
  rcases hS with ⟨hScl, D, E, hD, hE, hDne, hEne, hDE, hcov⟩
  -- Pick a composant `C` NOT containing `originBH`!
  let s_base : CantorSeq := fun n => n % 2 = 0
  -- Wait: any `p₀` with `originBH ∉ composant p₀`! Since `countable_strands_meeting_composant originBH`
  -- is countable and `CantorSeq` is uncountable, pick `s₀` outside it!
  have hunc : ¬ (Set.univ : Set CantorSeq).Countable := by
    intro hc
    have hcard := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hc)
    have h2 : Cardinal.mk CantorSeq = Cardinal.continuum := by
      rw [← Cardinal.two_power_aleph0]; simp [CantorSeq]
    rw [h2] at hcard
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard
  have hex_s : ∃ s₀ : CantorSeq, ¬ (upperStrand s₀ ∩ composant originBH).Nonempty := by
    by_contra hall; push Not at hall
    exact hunc ((countable_strands_meeting_composant originBH).mono fun s _ => hall s)
  rcases hex_s with ⟨s₀, hs₀⟩
  let p₀ := uPt s₀ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hCdense : Dense (composant p₀) := dense_composant p₀
  have h0not : originBH ∉ composant p₀ := fun h =>
    hs₀ ⟨p₀, ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩, composant_symm h⟩
  rcases dense_iff_inter_open.mp hCdense D hD hDne with ⟨x, hxD, hxC⟩
  rcases dense_iff_inter_open.mp hCdense E hE hEne with ⟨y, hyE, hyC⟩
  have hx0 : x ≠ originBH := fun h => h0not (h ▸ hxC)
  have hy0 : y ≠ originBH := fun h => h0not (h ▸ hyC)
  rcases mem_composant_iff.mp (composant_trans (composant_symm hxC) hyC) with ⟨M, u, hxM, hyM⟩
  rcases exists_iter_py_pos hx0 with ⟨N₁, hN₁⟩
  rcases exists_iter_py_pos hy0 with ⟨N₂, hN₂⟩
  let N := max M (max N₁ N₂)
  have hpy_iter (r : ℕ) (z : BH) (hz : 0 < py z.1) : 0 < py ((Phi^[r] z).1) := by
    induction r with
    | zero => exact hz
    | succ r ih => rw [Function.iterate_succ_apply']; exact py_pos_Phi_of_py_pos ih
  have hxNpos : 0 < py ((Phi^[N] x).1) := by
    rw [show N = (N - N₁) + N₁ by omega, Function.iterate_add_apply]
    exact hpy_iter (N - N₁) _ hN₁
  have hyNpos : 0 < py ((Phi^[N] y).1) := by
    rw [show N = (N - N₂) + N₂ by omega, Function.iterate_add_apply]
    exact hpy_iter (N - N₂) _ hN₂
  have hlift (r : ℕ) : ∀ v z, z ∈ upperStrand v → (Phi^[r] z) ∈ upperStrand (psi^[r] v) := by
    induction r with
    | zero => intro v z hz; exact hz
    | succ r ih =>
      intro v z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Phi_image_upperStrand_subset _ ⟨Phi^[r] z, ih v z hz, rfl⟩
  let uN := psi^[N - M] u
  have hxN : Phi^[N] x ∈ upperStrand uN := by
    rw [show N = (N - M) + M by omega, Function.iterate_add_apply]
    exact hlift (N - M) u _ hxM
  have hyN : Phi^[N] y ∈ upperStrand uN := by
    rw [show N = (N - M) + M by omega, Function.iterate_add_apply]
    exact hlift (N - M) u _ hyM
  rcases hxN with ⟨t₁, _, hxEq⟩
  rcases hyN with ⟨t₂, _, hyEq⟩
  have ht₁ : t₁ ∈ Set.Ioo (0 : ℝ) 1 := (py_upperArch_pos_iff uN t₁).mp (hxEq ▸ hxNpos)
  have ht₂ : t₂ ∈ Set.Ioo (0 : ℝ) 1 := (py_upperArch_pos_iff uN t₂).mp (hyEq ▸ hyNpos)
  have htne : t₁ ≠ t₂ := by
    intro heq
    have hxy : Phi^[N] x = Phi^[N] y := Subtype.ext (hxEq.trans (heq ▸ hyEq.symm))
    have : x = y := (Phi.bijective.iterate N).1 hxy
    exact Set.disjoint_left.mp hDE hxD (this ▸ hyE)
  -- Define shifted open sets `D' = Phi^[N] '' D`, `E' = Phi^[N] '' E`!
  let D' := (Phi^[N]) '' D
  let E' := (Phi^[N]) '' E
  have hD' : IsOpen D' := by
    have heq : D' = (Phi.symm^[N]) ⁻¹' D := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨Phi.symm^[N] z, hz, by simp⟩
    rw [heq]; exact hD.preimage (Phi.symm.continuous.iterate N)
  have hE' : IsOpen E' := by
    have heq : E' = (Phi.symm^[N]) ⁻¹' E := by
      ext z; constructor
      · rintro ⟨w, hw, rfl⟩; simpa using hw
      · intro hz; exact ⟨Phi.symm^[N] z, hz, by simp⟩
    rw [heq]; exact hE.preimage (Phi.symm.continuous.iterate N)
  -- Helper to construct the section when `t₁ < t₂` (symmetric if `t₂ < t₁`)!
  have hbuild (A₀ B₀ : Set BH) (hA₀ : IsOpen A₀) (hB₀ : IsOpen B₀) (hAB₀ : Disjoint A₀ B₀)
      (hcov₀ : Sᶜ = A₀ ∪ B₀) (s₁ s₂ : ℝ) (hs₁ : s₁ ∈ Set.Ioo (0 : ℝ) 1)
      (hs₂ : s₂ ∈ Set.Ioo (0 : ℝ) 1) (hslt : s₁ < s₂)
      (h1 : uPt uN s₁ ⟨hs₁.1.le, hs₁.2.le⟩ ∈ (Phi^[N]) '' A₀)
      (h2 : uPt uN s₂ ⟨hs₂.1.le, hs₂.2.le⟩ ∈ (Phi^[N]) '' B₀) :
      ∃ U : Sec, InG S U := by
    let f : CantorSeq × Set.Icc (0 : ℝ) 1 → BH := fun z => uPt z.1 z.2.1 z.2.2
    have hf : Continuous f := by
      rw [continuous_induced_rng]
      exact continuous_upperArch.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hA' : IsOpen ((Phi^[N]) '' A₀) := by
      have : (Phi^[N]) '' A₀ = (Phi.symm^[N]) ⁻¹' A₀ := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨Phi.symm^[N] z, hz, by simp⟩
      rw [this]; exact hA₀.preimage (Phi.symm.continuous.iterate N)
    have hB' : IsOpen ((Phi^[N]) '' B₀) := by
      have : (Phi^[N]) '' B₀ = (Phi.symm^[N]) ⁻¹' B₀ := by
        ext z; constructor
        · rintro ⟨w, hw, rfl⟩; simpa using hw
        · intro hz; exact ⟨Phi.symm^[N] z, hz, by simp⟩
      rw [this]; exact hB₀.preimage (Phi.symm.continuous.iterate N)
    rcases isOpen_prod_iff.mp (hA'.preimage hf) uN ⟨s₁, ⟨hs₁.1.le, hs₁.2.le⟩⟩ h1
      with ⟨U₁, V₁, hU₁, hV₁, hu1, hs1V, hprod1⟩
    rcases isOpen_prod_iff.mp (hB'.preimage hf) uN ⟨s₂, ⟨hs₂.1.le, hs₂.2.le⟩⟩ h2
      with ⟨U₂, V₂, hU₂, hV₂, hu2, hs2V, hprod2⟩
    rcases exists_cyl_subset_of_isOpen (hU₁.inter hU₂) ⟨hu1, hu2⟩ with ⟨m, hm⟩
    rcases Metric.isOpen_iff.mp hV₁ ⟨s₁, ⟨hs₁.1.le, hs₁.2.le⟩⟩ hs1V with ⟨δ₁, hδ₁, hball1⟩
    rcases Metric.isOpen_iff.mp hV₂ ⟨s₂, ⟨hs₂.1.le, hs₂.2.le⟩⟩ hs2V with ⟨δ₂, hδ₂, hball2⟩
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show s₁ < min ((s₁ + s₂) / 2) (s₁ + δ₁ / 2) by
      exact lt_min (by linarith) (by linarith))
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show max ((s₁ + s₂) / 2) (s₂ - δ₂ / 2) < s₂ by
      exact max_lt (by linarith) (by linarith))
    have ha0 : (0 : ℚ) < a := by exact_mod_cast (hs₁.1.trans ha1)
    have hab : a < b := by
      have h1' : (a : ℝ) < (s₁ + s₂) / 2 := lt_of_lt_of_le ha2 (min_le_left _ _)
      have h2' : (s₁ + s₂) / 2 < (b : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb1
      exact_mod_cast (h1'.trans h2')
    have hb1' : b < 1 := by exact_mod_cast (hb2.trans hs₂.2)
    let U0 : Sec := ⟨N, a, b, ha0, hab, hb1'⟩
    let W : Sec := U0.strip (prefixOf uN m)
    refine ⟨W, ?_⟩
    -- Prove `InG S W` using `A = secSet W ∩ A₀`, `B = secSet W ∩ B₀`!
    have hEndA : ∀ s ∈ Cyl (prefixOf uN m),
        secPt U0 s U0.a ⟨le_rfl, U0.hab_real.le⟩ ∈ A₀ := by
      intro s hsCyl
      have haV₁ : (⟨(a : ℝ), ⟨U0.ha_real.le, U0.hab_real.le.trans U0.hb_real.le⟩⟩ :
          Set.Icc (0 : ℝ) 1) ∈ V₁ := by
        apply hball1; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [lt_of_lt_of_le ha2 (min_le_right _ _)]
      have hmem : uPt s (a : ℝ) ⟨U0.ha_real.le, U0.hab_real.le.trans U0.hb_real.le⟩ ∈ (Phi^[N]) '' A₀ :=
        hprod1 (Set.mk_mem_prod (hm hsCyl).1 haV₁)
      rcases hmem with ⟨z, hzA, hzeq⟩
      have : secPt U0 s U0.a ⟨le_rfl, U0.hab_real.le⟩ = z := by
        unfold secPt U0; rw [← hzeq]; simp
      rwa [this]
    have hEndB : ∀ s ∈ Cyl (prefixOf uN m),
        secPt U0 s U0.b ⟨U0.hab_real.le, le_rfl⟩ ∈ B₀ := by
      intro s hsCyl
      have hbV₂ : (⟨(b : ℝ), ⟨U0.ha_real.le.trans U0.hab_real.le, U0.hb_real.le⟩⟩ :
          Set.Icc (0 : ℝ) 1) ∈ V₂ := by
        apply hball2; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
        linarith [lt_of_le_of_lt (le_max_right _ _) hb1]
      have hmem : uPt s (b : ℝ) ⟨U0.ha_real.le.trans U0.hab_real.le, U0.hb_real.le⟩ ∈ (Phi^[N]) '' B₀ :=
        hprod2 (Set.mk_mem_prod (hm hsCyl).2 hbV₂)
      rcases hmem with ⟨z, hzB, hzeq⟩
      have : secPt U0 s U0.b ⟨U0.hab_real.le, le_rfl⟩ = z := by
        unfold secPt U0; rw [← hzeq]; simp
      rwa [this]
    have hdisjEnds : Disjoint S (secEnds W) := by
      rw [Set.disjoint_left]
      intro q hqS hqE
      have hqAB : q ∈ A₀ ∪ B₀ := by
        rcases secEnds_strip_cases U0 (prefixOf uN m) with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
        · rcases hqE with hq0 | hq1
          · rw [hE0] at hq0; rcases hq0 with ⟨s, hsc, rfl⟩; exact Or.inl (hEndA s hsc)
          · rw [hE1] at hq1; rcases hq1 with ⟨s, hsc, rfl⟩; exact Or.inr (hEndB s hsc)
        · rcases hqE with hq0 | hq1
          · rw [hE0] at hq0; rcases hq0 with ⟨s, hsc, rfl⟩; exact Or.inr (hEndB s hsc)
          · rw [hE1] at hq1; rcases hq1 with ⟨s, hsc, rfl⟩; exact Or.inl (hEndA s hsc)
      rw [← hcov₀] at hqAB; exact hqAB hqS
    have hcl_open (O : Set BH) (hO : IsOpen O) (q : BH) (hqO : q ∈ O) (hqCl : q ∈ closure (secSet W)) :
        q ∈ closure (secSet W ∩ O) := by
      rw [mem_closure_iff]
      intro V hV hqV
      rcases mem_closure_iff.mp hqCl (V ∩ O) (hV.inter hO) ⟨hqV, hqO⟩ with ⟨z, ⟨hzV, hzO⟩, hzW⟩
      exact ⟨z, hzV, hzW, hzO⟩
    have hcovW : secSet W \ S = (secSet W ∩ A₀) ∪ (secSet W ∩ B₀) := by
      ext q; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
      have : q ∉ S ↔ q ∈ A₀ ∨ q ∈ B₀ := by rw [← Set.mem_compl_iff, hcov₀, Set.mem_union]
      rw [this]; tauto
    rcases secEnds_strip_cases U0 (prefixOf uN m) with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
    · refine ⟨hdisjEnds, secSet W ∩ A₀, secSet W ∩ B₀,
        (isOpen_secSet W).inter hA₀, (isOpen_secSet W).inter hB₀,
        hAB₀.mono Set.inter_subset_right Set.inter_subset_right, hcovW, ?_, ?_⟩
      · intro q hq0
        rw [hE0] at hq0; rcases hq0 with ⟨s, hsc, rfl⟩
        exact hcl_open A₀ hA₀ _ (hEndA s hsc)
          (closure_secSet W ▸ secEnds_subset_secClosure W (Or.inl (hE0 ▸ ⟨s, hsc, rfl⟩)))
      · intro q hq1
        rw [hE1] at hq1; rcases hq1 with ⟨s, hsc, rfl⟩
        exact hcl_open B₀ hB₀ _ (hEndB s hsc)
          (closure_secSet W ▸ secEnds_subset_secClosure W (Or.inr (hE1 ▸ ⟨s, hsc, rfl⟩)))
    · refine ⟨hdisjEnds, secSet W ∩ B₀, secSet W ∩ A₀,
        (isOpen_secSet W).inter hB₀, (isOpen_secSet W).inter hA₀,
        hAB₀.symm.mono Set.inter_subset_right Set.inter_subset_right,
        by rw [Set.union_comm]; exact hcovW, ?_, ?_⟩
      · intro q hq0
        rw [hE0] at hq0; rcases hq0 with ⟨s, hsc, rfl⟩
        exact hcl_open B₀ hB₀ _ (hEndB s hsc)
          (closure_secSet W ▸ secEnds_subset_secClosure W (Or.inl (hE0 ▸ ⟨s, hsc, rfl⟩)))
      · intro q hq1
        rw [hE1] at hq1; rcases hq1 with ⟨s, hsc, rfl⟩
        exact hcl_open A₀ hA₀ _ (hEndA s hsc)
          (closure_secSet W ▸ secEnds_subset_secClosure W (Or.inr (hE1 ▸ ⟨s, hsc, rfl⟩)))
  rcases lt_or_gt_of_ne htne with hlt | hgt
  · exact hbuild D E hD hE hDE hcov t₁ t₂ ht₁ ht₂ hlt
      (by rw [show uPt uN t₁ ⟨ht₁.1.le, ht₁.2.le⟩ = Phi^[N] x from Subtype.ext hxEq.symm]; exact ⟨x, hxD, rfl⟩)
      (by rw [show uPt uN t₂ ⟨ht₂.1.le, ht₂.2.le⟩ = Phi^[N] y from Subtype.ext hyEq.symm]; exact ⟨y, hyE, rfl⟩)
  · exact hbuild E D hE hD hDE.symm (by rw [Set.union_comm]; exact hcov) t₂ t₁ ht₂ ht₁ hgt
      (by rw [show uPt uN t₂ ⟨ht₂.1.le, ht₂.2.le⟩ = Phi^[N] y from Subtype.ext hyEq.symm]; exact ⟨y, hyE, rfl⟩)
      (by rw [show uPt uN t₁ ⟨ht₁.1.le, ht₁.2.le⟩ = Phi^[N] x from Subtype.ext hxEq.symm]; exact ⟨x, hxD, rfl⟩)

/-! ### 4. Restricting a Separating Set `S` to `S ∩ secSet Q` and `J ∈ G(S ∩ Q) → ∃ V ⊆ J ∩ Q, V ∈ G(S)` -/

/-- If `Q ∈ G(S)`, then `S ∩ secSet Q` is a separating set of `BH`, and `Q ∈ G(S ∩ secSet Q)`.
Moreover, if `Q` is a block of `Z`, then `Z ∈ G(S ∩ secSet Q)`! -/
lemma isSeparating_inter_secSet {S : Set BH} {Q : Sec} (hS : IsClosed S) (hQ : InG S Q) :
    IsSeparating (S ∩ secSet Q) ∧ InG (S ∩ secSet Q) Q := by
  rcases hQ with ⟨hdisj, A, B, hA, hB, hAB, hcov, h0, h1⟩
  rcases inG_collar hS hdisj hA hB hAB hcov h0 h1 with ⟨δ, hδ, hδmid, hAcol, hBcol⟩
  have hcl : IsClosed (S ∩ secSet Q) := by
    rw [← inG_inter_secClosure_eq ⟨hdisj, A, B, hA, hB, hAB, hcov, h0, h1⟩]
    exact hS.inter (isClosed_secClosure Q)
  -- Build open separation `D* = sideLeft Q ∪ A ∪ secEnd0 Q` and `E* = sideRight Q ∪ B ∪ secEnd1 Q`!
  let Dstar : Set BH := sideLeft Q ∪ A ∪ secEnd0 Q
  let Estar : Set BH := sideRight Q ∪ B ∪ secEnd1 Q
  obtain ⟨a', ha1, ha2⟩ := exists_rat_btwn (show (Q.a : ℝ) < Q.a + δ by linarith)
  have ha'gt : Q.a < a' := by exact_mod_cast ha1
  have ha'le : a' ≤ Q.b := by exact_mod_cast (ha2.trans (by linarith : (Q.a : ℝ) + δ < Q.b)).le
  have hDstar_eq : Dstar =
      (sideLeft Q ∪ { p | ∃ s ∈ Cyl [], ∃ t : ℝ, ∃ ht : t ∈ Set.Ico (Q.a : ℝ) (a' : ℝ),
        p = secPt Q s t ⟨ht.1, le_trans ht.2.le (by exact_mod_cast ha'le)⟩ }) ∪ A := by
    ext p; simp only [Dstar, Set.mem_union, Set.mem_ofPred_eq, cyl_nil, Set.mem_univ, true_and]
    constructor
    · rintro ((hL | hAp) | ⟨s, rfl⟩)
      · exact Or.inl (Or.inl hL)
      · exact Or.inr hAp
      · exact Or.inl (Or.inr ⟨s, Q.a, ⟨le_rfl, by exact_mod_cast ha'gt⟩, rfl⟩)
    · rintro ((hL | ⟨s, t, ht, rfl⟩) | hAp)
      · exact Or.inl (Or.inl hL)
      · rcases eq_or_lt_of_le ht.1 with hta | hta
        · subst hta; exact Or.inr ⟨s, rfl⟩
        · exact Or.inl (Or.inr (hAcol s t ⟨hta, lt_trans ht.2 ha2⟩))
      · exact Or.inl (Or.inr hAp)
  have hDopen : IsOpen Dstar := by
    rw [hDstar_eq]
    exact (isOpen_sideLeft_union_halfBox Q [] a' ha'gt.le ha'le).union hA
  obtain ⟨b', hb1, hb2⟩ := exists_rat_btwn (show (Q.b : ℝ) - δ < Q.b by linarith)
  have hb'lt : b' < Q.b := by exact_mod_cast hb2
  have hb'ge : Q.a ≤ b' := by exact_mod_cast ((show (Q.a : ℝ) < Q.b - δ by linarith).trans hb1).le
  have hEstar_eq : Estar =
      sideRight Q ∪ secSet (rightOpenBox Q [] b' hb'ge hb'lt.le) ∪ B := by
    ext p; simp only [Estar, Set.mem_union]
    unfold rightOpenBox
    rw [secSet_strip]
    simp only [cyl_nil, Set.mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · rintro ((hR | hBp) | ⟨s, rfl⟩)
      · exact Or.inl (Or.inl hR)
      · exact Or.inr hBp
      · left; right
        refine ⟨s, Q.b, ⟨by exact_mod_cast hb'lt, ?_⟩, rfl⟩
        push_cast; linarith [Q.hb_real]
    · rintro ((hR | ⟨s, t, ht, rfl⟩) | hBp)
      · exact Or.inl (Or.inl hR)
      · rcases lt_trichotomy t (Q.b : ℝ) with hlt | heq | hgt
        · exact Or.inl (Or.inr (hBcol s t ⟨lt_trans hb1 ht.1, hlt⟩))
        · subst heq; exact Or.inr ⟨s, rfl⟩
        · left; left
          rw [sideRight_eq_preimage, Set.mem_preimage]
          left
          have hpy : 0 < py (upperArch s t) :=
            (py_upperArch_pos_iff s t).mpr ⟨lt_trans (by exact_mod_cast (lt_of_lt_of_le Q.ha hb'ge)) ht.1,
              lt_trans ht.2 (by push_cast; linarith [Q.hb_real])⟩
          simpa [secPt, uPt, recoverUpperT_upperArch] using And.intro hpy hgt
      · exact Or.inl (Or.inr hBp)
  have hEopen : IsOpen Estar := by
    rw [hEstar_eq]
    exact ((isOpen_sideRight Q).union (isOpen_secSet _)).union hB
  have hdisjDE : Disjoint Dstar Estar := by
    rw [Set.disjoint_left]
    intro p hDp hEp
    have hAsub : A ⊆ secSet Q := fun x hx => (hcov.symm ▸ Set.mem_union_left B hx).1
    have hBsub : B ⊆ secSet Q := fun x hx => (hcov.symm ▸ Set.mem_union_right A hx).1
    have hLdisjCl : Disjoint (sideLeft Q) (secClosure Q) := by
      rw [Set.disjoint_left]; intro x hxL hxC; exact (sideLeft_union_sideRight Q ▸ Set.mem_union_left _ hxL) hxC
    have hRdisjCl : Disjoint (sideRight Q) (secClosure Q) := by
      rw [Set.disjoint_left]; intro x hxR hxC; exact (sideLeft_union_sideRight Q ▸ Set.mem_union_right _ hxR) hxC
    rcases hDp with (hL | hAp) | hE0 <;> rcases hEp with (hR | hBp) | hE1
    · exact Set.disjoint_left.mp (disjoint_sideLeft_sideRight Q) hL hR
    · exact Set.disjoint_left.mp hLdisjCl hL (secSet_subset_secClosure Q (hBsub hBp))
    · exact Set.disjoint_left.mp hLdisjCl hL (secEnds_subset_secClosure Q (Or.inr hE1))
    · exact Set.disjoint_left.mp hRdisjCl hR (secSet_subset_secClosure Q (hAsub hAp))
    · exact Set.disjoint_left.mp hAB hAp hBp
    · rcases hE1 with ⟨s, rfl⟩
      rcases hAsub hAp with ⟨s', t', ht', heq⟩
      linarith [(secPt_injective Q heq).2, ht'.2]
    · exact Set.disjoint_left.mp hRdisjCl hR (secEnds_subset_secClosure Q (Or.inl hE0))
    · rcases hE0 with ⟨s, rfl⟩
      rcases hBsub hBp with ⟨s', t', ht', heq⟩
      linarith [(secPt_injective Q heq).2, ht'.1]
    · rcases hE0 with ⟨s, rfl⟩; rcases hE1 with ⟨s', heq⟩
      linarith [(secPt_injective Q heq).2, Q.hab_real]
  have hcovDE : (S ∩ secSet Q)ᶜ = Dstar ∪ Estar := by
    ext p
    simp only [Set.mem_compl_iff, Set.mem_inter_iff, Set.mem_union, Dstar, Estar]
    constructor
    · intro hnot
      by_cases hpCl : p ∈ secClosure Q
      · by_cases hpQ : p ∈ secSet Q
        · have hpnotS : p ∉ S := fun h => hnot ⟨h, hpQ⟩
          rcases (Set.ext_iff.mp hcov p).mp ⟨hpQ, hpnotS⟩ with hAp | hBp
          · exact Or.inl (Or.inl (Or.inr hAp))
          · exact Or.inr (Or.inl (Or.inr hBp))
        · rcases (Set.ext_iff.mp (secClosure_diff_secSet Q) p).mp ⟨hpCl, hpQ⟩ with h0p | h1p
          · exact Or.inl (Or.inr h0p)
          · exact Or.inr (Or.inr h1p)
      · rcases (Set.ext_iff.mp (sideLeft_union_sideRight Q) p).mpr hpCl with hL | hR
        · exact Or.inl (Or.inl (Or.inl hL))
        · exact Or.inr (Or.inl (Or.inl hR))
    · rintro (((hL | hAp) | h0p) | ((hR | hBp) | h1p)) ⟨hpS, hpQ⟩
      · exact (sideLeft_union_sideRight Q ▸ Set.mem_union_left _ hL) (secSet_subset_secClosure Q hpQ)
      · exact (hcov.symm ▸ Set.mem_union_left B hAp).2 hpS
      · exact Set.disjoint_left.mp hdisj hpS (Or.inl h0p)
      · exact (sideLeft_union_sideRight Q ▸ Set.mem_union_right _ hR) (secSet_subset_secClosure Q hpQ)
      · exact (hcov.symm ▸ Set.mem_union_right A hBp).2 hpS
      · exact Set.disjoint_left.mp hdisj hpS (Or.inr h1p)
  refine ⟨⟨hcl, Dstar, Estar, hDopen, hEopen,
    (sideLeft_nonempty Q).mono fun x hx => Or.inl (Or.inl hx),
    (sideRight_nonempty Q).mono fun x hx => Or.inl (Or.inl hx), hdisjDE, hcovDE⟩, ?_⟩
  refine ⟨hdisj.mono_left Set.inter_subset_left, A, B, hA, hB, hAB, ?_, h0, h1⟩
  ext p; rw [← hcov]; simp

lemma inG_inter_block_super {S : Set BH} {Z : Sec} {a' b' : ℚ}
    (ha' : Z.a ≤ a') (hab' : a' < b') (hb' : b' ≤ Z.b)
    (hS : IsClosed S) (hQ : InG S (Z.block a' b' ha' hab' hb')) :
    InG (S ∩ secSet (Z.block a' b' ha' hab' hb')) Z := by
  let Q := Z.block a' b' ha' hab' hb'
  rcases isSeparating_inter_secSet hS hQ with ⟨⟨_, Dstar, Estar, hD, hE, _, _, hDE, hcov⟩, _⟩
  -- Need `secEnd0 Z ⊆ Dstar` and `secEnd1 Z ⊆ Estar` (or swapped)!
  -- Even cleaner: build `Dstar` and `Estar` directly from `hQ`, so we KNOW `sideLeft Q ⊆ Dstar` and `sideRight Q ⊆ Estar`!
  rcases hQ with ⟨hdisj, A, B, hA, hB, hAB, hcovQ, h0, h1⟩
  rcases inG_collar hS hdisj hA hB hAB hcovQ h0 h1 with ⟨δ, hδ, hδmid, hAcol, hBcol⟩
  have hQsubZ : secSet Q ⊆ secSet Z := by
    rintro _ ⟨s, t, ht, rfl⟩
    exact ⟨s, t, ⟨lt_of_le_of_lt (by exact_mod_cast ha') ht.1,
      lt_of_lt_of_le ht.2 (by exact_mod_cast hb')⟩, rfl⟩
  have hdisjEnds : Disjoint (S ∩ secSet Q) (secEnds Z) := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hpQ⟩ hpEnd
    have hpZ := hQsubZ hpQ
    exact (secClosure_diff_secSet Z ▸ hpEnd).2 hpZ
  -- Build open sets `A_Z` and `B_Z` inside `secSet Z \ (S ∩ secSet Q)`:
  let AZ := (secSet Z ∩ sideLeft Q) ∪ A ∪ (secSet Z ∩ secEnd0 Q)
  let BZ := (secSet Z ∩ sideRight Q) ∪ B ∪ (secSet Z ∩ secEnd1 Q)
  -- Re-use `Dstar, Estar` openness: `AZ = secSet Z ∩ Dstar`, `BZ = secSet Z ∩ Estar`!
  obtain ⟨a1, ha1, ha2⟩ := exists_rat_btwn (show (Q.a : ℝ) < Q.a + δ by linarith)
  have ha1gt : Q.a < a1 := by exact_mod_cast ha1
  have ha1le : a1 ≤ Q.b := by exact_mod_cast (ha2.trans (by linarith : (Q.a : ℝ) + δ < Q.b)).le
  let D0 := (sideLeft Q ∪ { p | ∃ s ∈ Cyl [], ∃ t : ℝ, ∃ ht : t ∈ Set.Ico (Q.a : ℝ) (a1 : ℝ),
      p = secPt Q s t ⟨ht.1, le_trans ht.2.le (by exact_mod_cast ha1le)⟩ }) ∪ A
  have hD0open : IsOpen D0 := (isOpen_sideLeft_union_halfBox Q [] a1 ha1gt.le ha1le).union hA
  obtain ⟨b1, hb1, hb2⟩ := exists_rat_btwn (show (Q.b : ℝ) - δ < Q.b by linarith)
  have hb1lt : b1 < Q.b := by exact_mod_cast hb2
  have hb1ge : Q.a ≤ b1 := by exact_mod_cast ((show (Q.a : ℝ) < Q.b - δ by linarith).trans hb1).le
  let E0 := sideRight Q ∪ secSet (rightOpenBox Q [] b1 hb1ge hb1lt.le) ∪ B
  have hE0open : IsOpen E0 := ((isOpen_sideRight Q).union (isOpen_secSet _)).union hB
  have hAZeq : AZ = secSet Z ∩ D0 := by
    ext p
    have hAsub : A ⊆ secSet Z := fun x hx => hQsubZ (hcovQ.symm ▸ Set.mem_union_left B hx).1
    constructor
    · rintro ((⟨hpZ, hpL⟩ | hpA) | ⟨hpZ, ⟨s, rfl⟩⟩)
      · exact ⟨hpZ, Or.inl (Or.inl hpL)⟩
      · exact ⟨hAsub hpA, Or.inr hpA⟩
      · exact ⟨hpZ, Or.inl (Or.inr ⟨s, cyl_nil.symm ▸ Set.mem_univ s, Q.a, ⟨le_rfl, by exact_mod_cast ha1gt⟩, rfl⟩)⟩
    · rintro ⟨hpZ, (hpL | ⟨s, _, t, ht, rfl⟩) | hpA⟩
      · exact Or.inl (Or.inl ⟨hpZ, hpL⟩)
      · rcases eq_or_lt_of_le ht.1 with hta | hta
        · subst hta; exact Or.inr ⟨hpZ, s, rfl⟩
        · exact Or.inl (Or.inr (hAcol s t ⟨hta, lt_trans ht.2 ha2⟩))
      · exact Or.inl (Or.inr hpA)
  have hBZeq : BZ = secSet Z ∩ E0 := by
    ext p
    have hBsub : B ⊆ secSet Z := fun x hx => hQsubZ (hcovQ.symm ▸ Set.mem_union_right A hx).1
    constructor
    · rintro ((⟨hpZ, hpR⟩ | hpB) | ⟨hpZ, ⟨s, rfl⟩⟩)
      · exact ⟨hpZ, Or.inl (Or.inl hpR)⟩
      · exact ⟨hBsub hpB, Or.inr hpB⟩
      · refine ⟨hpZ, Or.inl (Or.inr ?_)⟩
        unfold rightOpenBox; rw [secSet_strip]
        exact ⟨s, cyl_nil.symm ▸ Set.mem_univ s, Q.b, ⟨by exact_mod_cast hb1lt, by push_cast; linarith [Q.hb_real]⟩, rfl⟩
    · rintro ⟨hpZ, (hpR | hpW) | hpB⟩
      · exact Or.inl (Or.inl ⟨hpZ, hpR⟩)
      · unfold rightOpenBox at hpW; rw [secSet_strip] at hpW
        rcases hpW with ⟨s, _, t, ht, rfl⟩
        rcases lt_trichotomy t (Q.b : ℝ) with hlt | heq | hgt
        · exact Or.inl (Or.inr (hBcol s t ⟨lt_trans hb1 ht.1, hlt⟩))
        · subst heq; exact Or.inr ⟨hpZ, s, rfl⟩
        · left; left; refine ⟨hpZ, ?_⟩
          rw [sideRight_eq_preimage, Set.mem_preimage]; left
          have hpy : 0 < py (upperArch s t) :=
            (py_upperArch_pos_iff s t).mpr ⟨lt_trans (by exact_mod_cast (lt_of_lt_of_le Q.ha hb1ge)) ht.1,
              lt_trans ht.2 (by push_cast; linarith [Q.hb_real])⟩
          simpa [secPt, uPt, recoverUpperT_upperArch] using And.intro hpy hgt
      · exact Or.inl (Or.inr hpB)
  have hAZopen : IsOpen AZ := hAZeq ▸ (isOpen_secSet Z).inter hD0open
  have hBZopen : IsOpen BZ := hBZeq ▸ (isOpen_secSet Z).inter hE0open
  have hdisjAB : Disjoint AZ BZ := by
    rw [Set.disjoint_left]
    intro p hpA hpB
    have hAsubQ : A ⊆ secSet Q := fun x hx => (hcovQ.symm ▸ Set.mem_union_left B hx).1
    have hBsubQ : B ⊆ secSet Q := fun x hx => (hcovQ.symm ▸ Set.mem_union_right A hx).1
    have hLdisjCl : Disjoint (sideLeft Q) (secClosure Q) := by
      rw [Set.disjoint_left]; intro x hxL hxC; exact (sideLeft_union_sideRight Q ▸ Set.mem_union_left _ hxL) hxC
    have hRdisjCl : Disjoint (sideRight Q) (secClosure Q) := by
      rw [Set.disjoint_left]; intro x hxR hxC; exact (sideLeft_union_sideRight Q ▸ Set.mem_union_right _ hxR) hxC
    rcases hpA with (⟨_, hL⟩ | hAp) | ⟨_, h0p⟩ <;> rcases hpB with (⟨_, hR⟩ | hBp) | ⟨_, h1p⟩
    · exact Set.disjoint_left.mp (disjoint_sideLeft_sideRight Q) hL hR
    · exact Set.disjoint_left.mp hLdisjCl hL (secSet_subset_secClosure Q (hBsubQ hBp))
    · exact Set.disjoint_left.mp hLdisjCl hL (secEnds_subset_secClosure Q (Or.inr h1p))
    · exact Set.disjoint_left.mp hRdisjCl hR (secSet_subset_secClosure Q (hAsubQ hAp))
    · exact Set.disjoint_left.mp hAB hAp hBp
    · rcases h1p with ⟨s, rfl⟩; rcases hAsubQ hAp with ⟨s', t', ht', heq⟩
      linarith [(secPt_injective Q heq).2, ht'.2]
    · exact Set.disjoint_left.mp hRdisjCl hR (secEnds_subset_secClosure Q (Or.inl h0p))
    · rcases h0p with ⟨s, rfl⟩; rcases hBsubQ hBp with ⟨s', t', ht', heq⟩
      linarith [(secPt_injective Q heq).2, ht'.1]
    · rcases h0p with ⟨s, rfl⟩; rcases h1p with ⟨s', heq⟩
      linarith [(secPt_injective Q heq).2, Q.hab_real]
  have hcovZ : secSet Z \ (S ∩ secSet Q) = AZ ∪ BZ := by
    ext p
    have hAsubZ : A ⊆ secSet Z := fun x hx => hQsubZ (hcovQ.symm ▸ Set.mem_union_left B hx).1
    have hBsubZ : B ⊆ secSet Z := fun x hx => hQsubZ (hcovQ.symm ▸ Set.mem_union_right A hx).1
    constructor
    · rintro ⟨hpZ, hpnot⟩
      by_cases hpCl : p ∈ secClosure Q
      · by_cases hpQ : p ∈ secSet Q
        · have hpnotS : p ∉ S := fun h => hpnot ⟨h, hpQ⟩
          rcases (Set.ext_iff.mp hcovQ p).mp ⟨hpQ, hpnotS⟩ with hAp | hBp
          · exact Or.inl (Or.inl (Or.inr hAp))
          · exact Or.inr (Or.inl (Or.inr hBp))
        · rcases (Set.ext_iff.mp (secClosure_diff_secSet Q) p).mp ⟨hpCl, hpQ⟩ with h0p | h1p
          · exact Or.inl (Or.inr ⟨hpZ, h0p⟩)
          · exact Or.inr (Or.inr ⟨hpZ, h1p⟩)
      · rcases (Set.ext_iff.mp (sideLeft_union_sideRight Q) p).mpr hpCl with hL | hR
        · exact Or.inl (Or.inl (Or.inl ⟨hpZ, hL⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨hpZ, hR⟩))
    · rintro (((⟨hpZ, hL⟩ | hAp) | ⟨hpZ, h0p⟩) | ((⟨hpZ, hR⟩ | hBp) | ⟨hpZ, h1p⟩))
      · exact ⟨hpZ, fun ⟨_, hpQ⟩ => (sideLeft_union_sideRight Q ▸ Set.mem_union_left _ hL) (secSet_subset_secClosure Q hpQ)⟩
      · exact ⟨hAsubZ hAp, fun ⟨hpS, _⟩ => (hcovQ.symm ▸ Set.mem_union_left B hAp).2 hpS⟩
      · exact ⟨hpZ, fun ⟨hpS, _⟩ => Set.disjoint_left.mp hdisj hpS (Or.inl h0p)⟩
      · exact ⟨hpZ, fun ⟨_, hpQ⟩ => (sideLeft_union_sideRight Q ▸ Set.mem_union_right _ hR) (secSet_subset_secClosure Q hpQ)⟩
      · exact ⟨hBsubZ hBp, fun ⟨hpS, _⟩ => (hcovQ.symm ▸ Set.mem_union_right A hBp).2 hpS⟩
      · exact ⟨hpZ, fun ⟨hpS, _⟩ => Set.disjoint_left.mp hdisj hpS (Or.inr h1p)⟩
  have hcl0 : secEnd0 Z ⊆ closure AZ := by
    rintro _ ⟨s, rfl⟩
    by_cases hZa : Z.a = a'
    · -- `secEnd0 Z = secEnd0 Q ⊆ closure A ⊆ closure AZ`!
      have h0p : secPt Z s (Z.a : ℝ) ⟨le_rfl, Z.hab_real.le⟩ ∈ secEnd0 Q := by
        refine ⟨s, ?_⟩; unfold secPt Q Sec.block; simp [hZa]
      exact (closure_mono (fun x hx => Or.inl (Or.inr hx))) (h0 h0p)
    · have hlt : (Z.a : ℝ) < (a' : ℝ) := by exact_mod_cast (lt_of_le_of_ne ha' hZa)
      have hpL : secPt Z s (Z.a : ℝ) ⟨le_rfl, Z.hab_real.le⟩ ∈ sideLeft Q := by
        rw [sideLeft_eq_preimage, Set.mem_preimage]; left
        have hpy : 0 < py (upperArch s (Z.a : ℝ)) :=
          (py_upperArch_pos_iff s _).mpr ⟨Z.ha_real, Z.hab_real.trans Z.hb_real⟩
        simpa [secPt, uPt, Q, Sec.block, recoverUpperT_upperArch] using And.intro hpy hlt
      rw [mem_closure_iff]
      intro O hO hpO
      have hclZ : secPt Z s (Z.a : ℝ) ⟨le_rfl, Z.hab_real.le⟩ ∈ closure (secSet Z) :=
        closure_secSet Z ▸ secEnds_subset_secClosure Z (Or.inl ⟨s, rfl⟩)
      rcases mem_closure_iff.mp hclZ (O ∩ sideLeft Q) (hO.inter (isOpen_sideLeft Q)) ⟨hpO, hpL⟩
        with ⟨z, ⟨hzO, hzL⟩, hzZ⟩
      exact ⟨z, hzO, Or.inl (Or.inl ⟨hzZ, hzL⟩)⟩
  have hcl1 : secEnd1 Z ⊆ closure BZ := by
    rintro _ ⟨s, rfl⟩
    by_cases hZb : b' = Z.b
    · have h1p : secPt Z s (Z.b : ℝ) ⟨Z.hab_real.le, le_rfl⟩ ∈ secEnd1 Q := by
        refine ⟨s, ?_⟩; unfold secPt Q Sec.block; simp [hZb]
      exact (closure_mono (fun x hx => Or.inl (Or.inr hx))) (h1 h1p)
    · have hlt : (b' : ℝ) < (Z.b : ℝ) := by exact_mod_cast (lt_of_le_of_ne hb' hZb)
      have hpR : secPt Z s (Z.b : ℝ) ⟨Z.hab_real.le, le_rfl⟩ ∈ sideRight Q := by
        rw [sideRight_eq_preimage, Set.mem_preimage]; left
        have hpy : 0 < py (upperArch s (Z.b : ℝ)) :=
          (py_upperArch_pos_iff s _).mpr ⟨Z.ha_real.trans Z.hab_real, Z.hb_real⟩
        simpa [secPt, uPt, Q, Sec.block, recoverUpperT_upperArch] using And.intro hpy hlt
      rw [mem_closure_iff]
      intro O hO hpO
      have hclZ : secPt Z s (Z.b : ℝ) ⟨Z.hab_real.le, le_rfl⟩ ∈ closure (secSet Z) :=
        closure_secSet Z ▸ secEnds_subset_secClosure Z (Or.inr ⟨s, rfl⟩)
      rcases mem_closure_iff.mp hclZ (O ∩ sideRight Q) (hO.inter (isOpen_sideRight Q)) ⟨hpO, hpR⟩
        with ⟨z, ⟨hzO, hzR⟩, hzZ⟩
      exact ⟨z, hzO, Or.inl (Or.inl ⟨hzZ, hzR⟩)⟩
  exact ⟨hdisjEnds, AZ, BZ, hAZopen, hBZopen, hdisjAB, hcovZ, hcl0, hcl1⟩

/-- Helper: given `J` and `Q` with `Q.k ≤ J.k`, `Phi^[J.k] '' secSet Q` is the finite disjoint
union of `secBox0` intervals for words `w` of length `J.k - Q.k`. -/
lemma secSet_inter_same_or_deeper {S : Set BH} {Q J : Sec}
    (hS : IsClosed S) (hQ : InG S Q) (hJ : InG (S ∩ secSet Q) J) (hk : Q.k ≤ J.k) :
    ∃ V : Sec, secSet V ⊆ secSet J ∩ secSet Q ∧ InG S V := by
  let S' := S ∩ secSet Q
  have hS'cl : IsClosed S' := (isSeparating_inter_secSet hS hQ).1.1
  rcases hJ with ⟨hJdisj, AJ, BJ, hAJ, hBJ, hABJ, hcovJ, hJ0, hJ1⟩
  rcases inG_collar hS'cl hJdisj hAJ hBJ hABJ hcovJ hJ0 hJ1 with ⟨δ, hδ, hδmid, hAJcol, hBJcol⟩
  let d := J.k - Q.k
  -- All words of length `d` give pairwise disjoint closed intervals `[q0 w, q1 w] = iterAngle w '' [Q.a, Q.b]`.
  -- Look at a single fiber `s₀ := fun _ => false` of `J`: `t ∈ (J.a, J.b)`!
  -- Define the finite list of intervals `I_w = (max J.a (q0 w), min J.b (q1 w))` that are nonempty!
  let Wlist : List (List Bool) :=
    (List.finRange (2 ^ d)).map fun idx =>
      List.ofFn fun i : Fin d => (idx.1 / 2 ^ i.1) % 2 = 1
  -- Even simpler: use `Finset.univ` over `Fin d → Bool`!
  let words : Finset (List Bool) := Finset.univ.image (fun f : Fin d → Bool => List.ofFn f)
  have hwords_len : ∀ w ∈ words, w.length = d := by
    intro w hw; rcases Finset.mem_image.mp hw with ⟨f, _, rfl⟩; simp
  have hmem_words : ∀ w : List Bool, w.length = d → w ∈ words := by
    intro w hw
    refine Finset.mem_image.mpr ⟨fun i => w[i.1]'(by omega), Finset.mem_univ _, ?_⟩
    apply List.ext_getElem (by simp [hw])
    intro i h1 h2; simp
  -- Every point `secPt J s t` belongs to `secSet Q` iff `t ∈ ⋃ w ∈ words, (q0 w, q1 w)`!
  have hmemQ_iff (s : CantorSeq) (t : ℝ) (ht : t ∈ Set.Icc (J.a : ℝ) (J.b : ℝ)) :
      secPt J s t ht ∈ secSet Q ↔
        ∃ w ∈ words, t ∈ Set.Ioo ((shrinkBounds w Q.a Q.b).1 : ℝ) ((shrinkBounds w Q.a Q.b).2 : ℝ) := by
    constructor
    · intro hpQ
      rw [mem_secSet_iff] at hpQ
      rcases hpQ with ⟨sQ, tQ, htQ, hQeq⟩
      let w := prefixOf sQ d
      have hw : w ∈ words := hmem_words w (prefixOf_length sQ d)
      refine ⟨w, hw, ?_⟩
      rw [← iterAngle_image_Ioo_shrinkBounds w Q.hab]
      -- Apply `Phi^[d]` to `Phi^[Q.k] (secPt J s t ht) = uPt sQ tQ`!
      have h1 : ((Phi^[J.k]) (secPt J s t ht)).1 = upperArch s t := by simp [secPt, uPt]
      have h2 : ((Phi^[J.k]) (secPt J s t ht)).1 = upperArch (psi^[d] sQ) (iterAngle w tQ) := by
        rw [show J.k = d + Q.k by omega, Function.iterate_add_apply]
        have hq' : (Phi^[Q.k]) (secPt J s t ht) =
            uPt sQ tQ ⟨le_trans Q.ha_real.le htQ.1.le, le_trans htQ.2.le Q.hb_real.le⟩ :=
          Subtype.ext hQeq
        rw [hq']
        simpa [w, prefixOf_length] using
          Phi_iter_upperArch (mem_cyl_prefixOf sQ d) ⟨le_trans Q.ha_real.le htQ.1.le, le_trans htQ.2.le Q.hb_real.le⟩
      have hteq : t = iterAngle w tQ := (upperArch_injective (h1.symm.trans h2)).2
      exact ⟨tQ, htQ, hteq.symm⟩
    · rintro ⟨w, hw, htW⟩
      rw [← iterAngle_image_Ioo_shrinkBounds w Q.hab] at htW
      rcases htW with ⟨tQ, htQ, rfl⟩
      rw [mem_secSet_iff]
      let sQ := liftWord w s
      have hsQ : sQ ∈ Cyl w := liftWord_mem_cyl w s
      refine ⟨sQ, tQ, htQ, ?_⟩
      have htQIcc : tQ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans Q.ha_real.le htQ.1.le, le_trans htQ.2.le Q.hb_real.le⟩
      have h1 : (Phi^[d]) (uPt sQ tQ htQIcc) = uPt s (iterAngle w tQ)
          ⟨le_trans J.ha_real.le ht.1, le_trans ht.2 J.hb_real.le⟩ := by
        apply Subtype.ext
        have hiter := Phi_iter_upperArch hsQ htQIcc
        rw [psi_iterate_liftWord, hwords_len w hw] at hiter
        exact hiter
      have h2 : (Phi^[d]) ((Phi^[Q.k]) (secPt J s (iterAngle w tQ) ht)) = (Phi^[d]) (uPt sQ tQ htQIcc) := by
        rw [← Function.iterate_add_apply, show d + Q.k = J.k by omega, h1]
        apply Subtype.ext; simp [secPt, uPt]
      exact congrArg Subtype.val ((Phi.bijective.iterate d).1 h2)
  -- Pick `s₀ = fun _ => false` and define the rightmost point in `[J.a, J.b]` where `secPt J s₀ t ∈ AJ`?
  -- Even cleaner: let `t_* = sSup { t ∈ (J.a, J.b) | ∀ r ∈ (J.a, t], secPt J s₀ r ∈ AJ }`? No!
  -- Look at the FINITE set `T` of left-endpoints `{ t ∈ [J.a, J.b] | t = J.a ∨ ∃ w ∈ words, t = (shrinkBounds w Q.a Q.b).1 ∨ t = (shrinkBounds w Q.a Q.b).2 }`!
  -- Actually even simpler: consider the connected component of `(J.a, J.b)`!
  -- Look at `K_bad := { t ∈ (J.a, J.b) | secPt J s₀ t ∈ S' }` ⊆ `⋃ w ∈ words, (q0 w, q1 w)`!
  -- Let `F := { w ∈ words | (Set.Ioo (J.a : ℝ) J.b ∩ Set.Ioo (shrinkBounds w Q.a Q.b).1 (shrinkBounds w Q.a Q.b).2).Nonempty }`!
  -- For EVERY `t ∈ (J.a, J.b) \ ⋃ w ∈ words, (q0 w, q1 w)`: `secPt J s₀ t ∉ secSet Q`, hence `∉ S'`, so `∈ AJ ∪ BJ`!
  -- Even simpler: let `t_sup := sSup { t ∈ Set.Ioo (J.a : ℝ) (J.b : ℝ) | secPt J s₀ t ∈ AJ }`!
  -- WAIT A SECOND!! CHECK `t_sup`!!
  -- 1. `{ t ∈ (J.a, J.b) | secPt J s₀ t ∈ AJ }` is nonempty (contains `J.a + δ/2`) and bounded above by `J.b - δ` (since `(J.b - δ, J.b)` lies in `BJ`, disjoint from `AJ`!!)!
  -- 2. So `t_sup ∈ [J.a + δ/2, J.b - δ] ⊂ (J.a, J.b)`!
  -- 3. `secPt J s₀ t_sup` CANNOT be in `AJ` (since `AJ` is open, `t_sup + ε` would be in `AJ`!) and CANNOT be in `BJ` (since `BJ` is open, `t_sup - ε` would be in `BJ`, contradicting `t_sup = sSup`!)!
  -- 4. THEREFORE **`secPt J s₀ t_sup ∈ S' = S ∩ secSet Q`!!**
  -- 5. By `hmemQ_iff`, there is a UNIQUE `w ∈ words` such that `t_sup ∈ (q0 w, q1 w)`!!
  -- 6. Now look at the interval `(l, r) := (max J.a (q0 w), min J.b (q1 w))`!
  --    - `l < t_sup < r`!
  --    - Is `secPt J s₀ r` in `BJ` (or `r = J.b`, so `secPt J s₀ (r - ε) ∈ BJ`)?!
  --      WAIT: `r > t_sup`, so EVERY `t ∈ (t_sup, J.b)` has `secPt J s₀ t ∉ AJ`!!
  --      In particular:
  --      - If `r = J.b`: for `t ∈ (J.b - δ, J.b)`, `secPt J s₀ t ∈ BJ`!
  --      - If `r = q1 w < J.b`: `secPt J s₀ (q1 w) ∉ secSet Q` (because `q1 w` is an ENDPOINT of `Q`, and distinct `w'` have STRICTLY DISJOINT CLOSED intervals `[q0 w', q1 w']`!!)!
  --        Therefore `secPt J s₀ r ∉ S'`, so `∈ AJ ∪ BJ`! Since `r > t_sup`, `secPt J s₀ r ∉ AJ`!
  --        THEREFORE **`secPt J s₀ r ∈ BJ`**!!
  --    - NOW CHECK THE LEFT END `l = max J.a (q0 w)`!!
  --      - If `l = J.a`: for `t ∈ (J.a, J.a + δ)`, `secPt J s₀ t ∈ AJ`!
  --      - If `l = q0 w > J.a`: could `secPt J s₀ (q0 w)` be in `BJ` instead of `AJ`?!
  --        YES if `t_sup` wasn't the FIRST `S'` point! Wait: if `secPt J s₀ (q0 w) ∈ BJ`, then since `t_sup > q0 w` is the sup of `AJ`, there IS some `t_A ∈ (q0 w, t_sup)` with `secPt J s₀ t_A ∈ AJ`!!
  --        So just pick a rational `a' ∈ (q0 w, t_sup)` with `secPt J s₀ a' ∈ AJ`, shrink `Cyl w'` around `s₀` so `Cyl w' × {a'} ⊆ AJ`!!
  --        AND THEN `(a', r)` HAS LEFT END IN `AJ` AND RIGHT END IN `BJ` (OR `J.b`) AND IS CONTAINED IN `secSet J ∩ secSet Q`!!
  -- WHOA!! STOP!! THAT `t_sup` PROOF IS **20 LINES LONG** AND COMPLETELY BYPASSES STEPPING OVER FINITE INTERVALS!!
  let s₀ : CantorSeq := fun _ => false
  let Tset : Set ℝ := { t | ∃ ht : t ∈ Set.Ioo (J.a : ℝ) (J.b : ℝ),
    secPt J s₀ t ⟨ht.1.le, ht.2.le⟩ ∈ AJ }
  have hTne : Tset.Nonempty :=
    ⟨J.a + δ / 2, ⟨by linarith, by linarith⟩, hAJcol s₀ (J.a + δ / 2) ⟨by linarith, by linarith⟩⟩
  have hTbdd : BddAbove Tset := by
    refine ⟨J.b - δ, ?_⟩
    rintro t ⟨ht, htA⟩
    by_contra hgt; push Not at hgt
    exact Set.disjoint_left.mp hABJ htA (hBJcol s₀ t ⟨hgt, ht.2⟩)
  let tsup := sSup Tset
  have htsup_gt : (J.a : ℝ) < tsup :=
    lt_of_lt_of_le (show (J.a : ℝ) < J.a + δ / 2 by linarith)
      (le_csSup hTbdd ⟨⟨by linarith, by linarith⟩, hAJcol s₀ (J.a + δ / 2) ⟨by linarith, by linarith⟩⟩)
  have htsup_lt : tsup < (J.b : ℝ) :=
    lt_of_le_of_lt (csSup_le hTne fun t ht => by
      by_contra hgt; push Not at hgt
      rcases ht with ⟨htIoo, htA⟩
      exact Set.disjoint_left.mp hABJ htA (hBJcol s₀ t ⟨hgt, htIoo.2⟩)) (by linarith)
  have htsup_Ioo : tsup ∈ Set.Ioo (J.a : ℝ) (J.b : ℝ) := ⟨htsup_gt, htsup_lt⟩
  have htsup_notA : secPt J s₀ tsup ⟨htsup_gt.le, htsup_lt.le⟩ ∉ AJ := by
    intro hA
    have hcont : Continuous (fun r : Set.Icc (J.a : ℝ) (J.b : ℝ) => secPt J s₀ r.1 r.2) :=
      (continuous_secPt J).comp (continuous_const.prodMk continuous_id)
    rcases Metric.isOpen_iff.mp (hAJ.preimage hcont) ⟨tsup, ⟨htsup_gt.le, htsup_lt.le⟩⟩ hA
      with ⟨ε, hε, hball⟩
    let r := tsup + min (ε / 2) ((J.b - tsup) / 2)
    have hr_gt : tsup < r := by linarith [lt_min (half_pos hε) (half_pos (sub_pos.mpr htsup_lt))]
    have hr_lt : r < J.b := by linarith [min_le_right (ε / 2) ((J.b - tsup) / 2)]
    have hrA : secPt J s₀ r ⟨(htsup_gt.trans hr_gt).le, hr_lt.le⟩ ∈ AJ := by
      exact @hball ⟨r, ⟨(htsup_gt.trans hr_gt).le, hr_lt.le⟩⟩ (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, show r - tsup = min (ε / 2) ((J.b - tsup) / 2) by ring,
          abs_of_pos (lt_min (half_pos hε) (half_pos (sub_pos.mpr htsup_lt)))]
        linarith [min_le_left (ε / 2) ((J.b - tsup) / 2)])
    exact not_lt_of_ge (le_csSup hTbdd ⟨⟨htsup_gt.trans hr_gt, hr_lt⟩, hrA⟩) hr_gt
  have htsup_notB : secPt J s₀ tsup ⟨htsup_gt.le, htsup_lt.le⟩ ∉ BJ := by
    intro hB
    have hcont : Continuous (fun r : Set.Icc (J.a : ℝ) (J.b : ℝ) => secPt J s₀ r.1 r.2) :=
      continuous_secPt_right J s₀
    rcases Metric.isOpen_iff.mp (hBJ.preimage hcont) ⟨tsup, ⟨htsup_gt.le, htsup_lt.le⟩⟩ hB
      with ⟨ε, hε, hball⟩
    rcases exists_lt_of_lt_csSup hTne (show tsup - ε / 2 < tsup by linarith) with ⟨t, ⟨htIoo, htA⟩, htgt⟩
    have htle : t ≤ tsup := le_csSup hTbdd ⟨htIoo, htA⟩
    have htB : secPt J s₀ t ⟨htIoo.1.le, htIoo.2.le⟩ ∈ BJ :=
      @hball ⟨t, ⟨htIoo.1.le, htIoo.2.le⟩⟩ (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        constructor <;> linarith)
    exact Set.disjoint_left.mp hABJ htA htB
  have htsup_S' : secPt J s₀ tsup ⟨htsup_gt.le, htsup_lt.le⟩ ∈ S' := by
    by_contra hnot
    have hmem : secPt J s₀ tsup ⟨htsup_gt.le, htsup_lt.le⟩ ∈ AJ ∪ BJ :=
      hcovJ ▸ ⟨⟨s₀, tsup, htsup_Ioo, rfl⟩, hnot⟩
    rcases hmem with hA | hB
    · exact htsup_notA hA
    · exact htsup_notB hB
  rcases (hmemQ_iff s₀ tsup ⟨htsup_gt.le, htsup_lt.le⟩).mp htsup_S'.2 with ⟨w, hw, htW⟩
  let q0 : ℚ := (shrinkBounds w Q.a Q.b).1
  let q1 : ℚ := (shrinkBounds w Q.a Q.b).2
  -- Find a rational `a_rat ∈ (max J.a q0, tsup)` with `secPt J s₀ a_rat ∈ AJ`!
  have hleft_lt : max (J.a : ℝ) (q0 : ℝ) < tsup := max_lt htsup_gt htW.1
  rcases exists_lt_of_lt_csSup hTne hleft_lt with ⟨tA, ⟨htAIoo, htAA⟩, htAgt⟩
  have htAle : tA ≤ tsup := le_csSup hTbdd ⟨htAIoo, htAA⟩
  have hcont_s0 : Continuous (fun r : Set.Icc (J.a : ℝ) (J.b : ℝ) => secPt J s₀ r.1 r.2) :=
    (continuous_secPt J).comp (continuous_const.prodMk continuous_id)
  rcases Metric.isOpen_iff.mp (hAJ.preimage hcont_s0) ⟨tA, ⟨htAIoo.1.le, htAIoo.2.le⟩⟩ htAA
    with ⟨εA, hεA, hballA⟩
  -- Pick rational `a_rat` strictly between `max J.a q0` and `tsup`, within `εA` of `tA`!
  have htAlt : tA < tsup := lt_of_le_of_ne htAle fun heq => htsup_notA (heq ▸ htAA)
  obtain ⟨a_rat, ha_lo, ha_hi⟩ := exists_rat_btwn
    (show max (max (J.a : ℝ) (q0 : ℝ)) (tA - εA / 2) < min tsup (tA + εA / 2) by
      exact max_lt (lt_min hleft_lt (by linarith [htAgt])) (lt_min (by linarith) (by linarith)))
  have ha_J : J.a < a_rat := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_left _ _) (le_max_left _ _)) ha_lo)
  have ha_q0 : q0 < a_rat := by
    exact_mod_cast (lt_of_le_of_lt (le_trans (le_max_right _ _) (le_max_left _ _)) ha_lo)
  have ha_tsup : (a_rat : ℝ) < tsup := lt_of_lt_of_le ha_hi (min_le_left _ _)
  have ha_A : secPt J s₀ (a_rat : ℝ) ⟨(by exact_mod_cast ha_J.le), (ha_tsup.trans htsup_lt).le⟩ ∈ AJ :=
    @hballA ⟨(a_rat : ℝ), ⟨by exact_mod_cast ha_J.le, (ha_tsup.trans htsup_lt).le⟩⟩ (by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : tA - εA / 2 < (a_rat : ℝ) := lt_of_le_of_lt (le_max_right _ _) ha_lo
      have h2 : (a_rat : ℝ) < tA + εA / 2 := lt_of_lt_of_le ha_hi (min_le_right _ _)
      constructor <;> linarith)
  -- Now determine the right rational endpoint `b_rat ∈ (tsup, min J.b q1]`:
  have hex_b : ∃ (b_rat : ℚ) (hbt : tsup < (b_rat : ℝ)) (hbJ : b_rat < J.b), b_rat < q1 ∧
      secPt J s₀ (b_rat : ℝ) ⟨(htsup_gt.trans hbt).le, by exact_mod_cast hbJ.le⟩ ∈ BJ := by
    by_cases hq1J : q1 < J.b
    · -- `secPt J s₀ q1 ∉ secSet Q` (since distinct `w'` have strictly disjoint `[q0 w', q1 w']`!)
      have hq1_notQ : secPt J s₀ (q1 : ℝ) ⟨(htsup_gt.trans htW.2).le, by exact_mod_cast hq1J.le⟩ ∉ secSet Q := by
        rw [hmemQ_iff]
        rintro ⟨w', hw', hq1in⟩
        by_cases heqw : w' = w
        · subst heqw; exact lt_irrefl (q1 : ℝ) hq1in.2
        · have hdisj := iterAngle_disjoint_of_ne
            ((hwords_len w' hw').trans (hwords_len w hw).symm) heqw
          have h1 : (q1 : ℝ) ∈ iterAngle w' '' Set.Icc (0 : ℝ) 1 := by
            have hsub : Set.Ioo ((shrinkBounds w' Q.a Q.b).1 : ℝ) ((shrinkBounds w' Q.a Q.b).2 : ℝ) ⊆
                iterAngle w' '' Set.Icc (0 : ℝ) 1 := by
              rw [← iterAngle_image_Ioo_shrinkBounds w' Q.hab]
              exact Set.image_mono fun x hx => ⟨le_trans Q.ha_real.le hx.1.le, le_trans hx.2.le Q.hb_real.le⟩
            exact hsub hq1in
          have h2 : (q1 : ℝ) ∈ iterAngle w '' Set.Icc (0 : ℝ) 1 := by
            have hsub : Set.Icc ((shrinkBounds w Q.a Q.b).1 : ℝ) ((shrinkBounds w Q.a Q.b).2 : ℝ) ⊆
                iterAngle w '' Set.Icc (0 : ℝ) 1 := by
              rw [← iterAngle_image_Icc_shrinkBounds w Q.hab.le]
              exact Set.image_mono fun x hx => ⟨le_trans Q.ha_real.le hx.1, le_trans hx.2 Q.hb_real.le⟩
            exact hsub ⟨by exact_mod_cast (shrinkBounds_valid w Q.ha Q.hab Q.hb).2.1.le, le_rfl⟩
          exact Set.disjoint_left.mp hdisj h1 h2
      have hq1_Ioo : (q1 : ℝ) ∈ Set.Ioo (J.a : ℝ) (J.b : ℝ) :=
        ⟨htsup_gt.trans htW.2, by exact_mod_cast hq1J⟩
      have hq1_AB : secPt J s₀ (q1 : ℝ) ⟨hq1_Ioo.1.le, hq1_Ioo.2.le⟩ ∈ AJ ∪ BJ :=
        hcovJ ▸ ⟨⟨s₀, q1, hq1_Ioo, rfl⟩, fun h => hq1_notQ h.2⟩
      have hq1_B : secPt J s₀ (q1 : ℝ) ⟨hq1_Ioo.1.le, hq1_Ioo.2.le⟩ ∈ BJ := by
        rcases hq1_AB with hA | hB
        · exfalso; exact not_lt_of_ge (le_csSup hTbdd ⟨hq1_Ioo, hA⟩) htW.2
        · exact hB
      rcases Metric.isOpen_iff.mp (hBJ.preimage hcont_s0) ⟨q1, ⟨hq1_Ioo.1.le, hq1_Ioo.2.le⟩⟩ hq1_B
        with ⟨εB, hεB, hballB⟩
      obtain ⟨b_rat, hb_lo, hb_hi⟩ := exists_rat_btwn
        (show max tsup ((q1 : ℝ) - εB / 2) < (q1 : ℝ) by exact max_lt htW.2 (by linarith))
      have hbtsup : tsup < (b_rat : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb_lo
      have hbq1 : b_rat < q1 := by exact_mod_cast hb_hi
      have hbJ : b_rat < J.b := hbq1.trans hq1J
      refine ⟨b_rat, hbtsup, hbJ, hbq1, ?_⟩
      exact @hballB ⟨(b_rat : ℝ), ⟨(htsup_gt.trans hbtsup).le, by exact_mod_cast hbJ.le⟩⟩ (by
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
        have h1 : (q1 : ℝ) - εB / 2 < (b_rat : ℝ) := lt_of_le_of_lt (le_max_right _ _) hb_lo
        constructor <;> linarith)
    · -- `J.b ≤ q1`! Pick `b_rat ∈ (max tsup (J.b - δ), J.b)`!
      have hJle : (J.b : ℝ) ≤ q1 := by exact_mod_cast (not_lt.mp hq1J)
      obtain ⟨b_rat, hb_lo, hb_hi⟩ := exists_rat_btwn
        (show max tsup ((J.b : ℝ) - δ) < (J.b : ℝ) by exact max_lt htsup_lt (by linarith))
      have hbtsup : tsup < (b_rat : ℝ) := lt_of_le_of_lt (le_max_left _ _) hb_lo
      have hbJ : b_rat < J.b := by exact_mod_cast hb_hi
      have hbq1 : b_rat < q1 := by exact_mod_cast (lt_of_lt_of_le hb_hi hJle)
      refine ⟨b_rat, hbtsup, hbJ, hbq1, ?_⟩
      exact hBJcol s₀ (b_rat : ℝ) ⟨lt_of_le_of_lt (le_max_right _ _) hb_lo, hb_hi⟩
  rcases hex_b with ⟨b_rat, hbtsup, hbJ, hbq1, hb_B⟩
  -- Shrink cylinder `Cyl u ∋ s₀` so `Cyl u × {a_rat} ⊆ AJ` AND `Cyl u × {b_rat} ⊆ BJ`!
  have hab_rat : a_rat < b_rat := by exact_mod_cast (ha_tsup.trans hbtsup)
  have hApre : IsOpen { s : CantorSeq |
      secPt J s (a_rat : ℝ) ⟨by exact_mod_cast ha_J.le, by exact_mod_cast (hab_rat.trans hbJ).le⟩ ∈ AJ } :=
    hAJ.preimage (continuous_secPt_left J (a_rat : ℝ) ⟨by exact_mod_cast ha_J.le, by exact_mod_cast (hab_rat.trans hbJ).le⟩)
  have hBpre : IsOpen { s : CantorSeq |
      secPt J s (b_rat : ℝ) ⟨by exact_mod_cast (ha_J.trans hab_rat).le, by exact_mod_cast hbJ.le⟩ ∈ BJ } :=
    hBJ.preimage (continuous_secPt_left J (b_rat : ℝ) ⟨by exact_mod_cast (ha_J.trans hab_rat).le, by exact_mod_cast hbJ.le⟩)
  rcases exists_cyl_subset_of_isOpen (hApre.inter hBpre) ⟨ha_A, hb_B⟩ with ⟨m, hm⟩
  let u := prefixOf s₀ m
  let V := J.box u a_rat b_rat ha_J.le hab_rat hbJ.le
  refine ⟨V, ?_, ?_⟩
  · -- `secSet V ⊆ secSet J ∩ secSet Q`!
    intro p hpV
    unfold V at hpV
    rw [secSet_box] at hpV
    rcases hpV with ⟨s, hsu, t, ht, rfl⟩
    have htJ : t ∈ Set.Ioo (J.a : ℝ) (J.b : ℝ) :=
      ⟨lt_trans (by exact_mod_cast ha_J) ht.1, lt_trans ht.2 (by exact_mod_cast hbJ)⟩
    refine ⟨⟨s, t, htJ, rfl⟩, ?_⟩
    rw [hmemQ_iff]
    exact ⟨w, hw, ⟨lt_trans (by exact_mod_cast ha_q0) ht.1, lt_trans ht.2 (by exact_mod_cast hbq1)⟩⟩
  · -- `InG S V`!
    have hVsubQ : secSet V ⊆ secSet Q := by
      intro p hpV
      unfold V at hpV; rw [secSet_box] at hpV
      rcases hpV with ⟨s, _, t, ht, rfl⟩
      rw [hmemQ_iff]
      exact ⟨w, hw, ⟨lt_trans (by exact_mod_cast ha_q0) ht.1, lt_trans ht.2 (by exact_mod_cast hbq1)⟩⟩
    have hVclSubQ : secClosure V ⊆ secSet Q := by
      intro p hpV
      unfold V at hpV; rw [secClosure_box] at hpV
      rcases hpV with ⟨s, _, t, ht, rfl⟩
      rw [hmemQ_iff]
      exact ⟨w, hw, ⟨lt_of_lt_of_le (by exact_mod_cast ha_q0) ht.1,
        lt_of_le_of_lt ht.2 (by exact_mod_cast hbq1)⟩⟩
    -- Ends of `V` lie in `AJ` and `BJ`, hence miss `S'` = `S ∩ secSet Q`, hence miss `S` (since `secClosure V ⊆ secSet Q`!)
    let JB := J.block a_rat b_rat ha_J.le hab_rat hbJ.le
    have hEndA : ∀ s ∈ Cyl u, secPt JB s JB.a ⟨le_rfl, JB.hab_real.le⟩ ∈ AJ := fun s hs => (hm hs).1
    have hEndB : ∀ s ∈ Cyl u, secPt JB s JB.b ⟨JB.hab_real.le, le_rfl⟩ ∈ BJ := fun s hs => (hm hs).2
    have hVeq : V = JB.strip u := rfl
    have hdisjEnds : Disjoint S (secEnds V) := by
      rw [Set.disjoint_left]
      intro p hpS hpE
      have hpS' : p ∈ S' := ⟨hpS, hVclSubQ (secEnds_subset_secClosure V hpE)⟩
      rw [hVeq] at hpE
      rcases secEnds_strip_cases JB u with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
      · rcases hpE with h0 | h1
        · rw [hE0] at h0; rcases h0 with ⟨s, hs, rfl⟩; exact (hcovJ.symm ▸ Set.mem_union_left BJ (hEndA s hs)).2 hpS'
        · rw [hE1] at h1; rcases h1 with ⟨s, hs, rfl⟩; exact (hcovJ.symm ▸ Set.mem_union_right AJ (hEndB s hs)).2 hpS'
      · rcases hpE with h0 | h1
        · rw [hE0] at h0; rcases h0 with ⟨s, hs, rfl⟩; exact (hcovJ.symm ▸ Set.mem_union_right AJ (hEndB s hs)).2 hpS'
        · rw [hE1] at h1; rcases h1 with ⟨s, hs, rfl⟩; exact (hcovJ.symm ▸ Set.mem_union_left BJ (hEndA s hs)).2 hpS'
    have hcovV : secSet V \ S = (secSet V ∩ AJ) ∪ (secSet V ∩ BJ) := by
      ext p
      have hVsubJ : secSet V ⊆ secSet J := by
        intro q hq; unfold V at hq; rw [secSet_box] at hq
        rcases hq with ⟨s, _, t, ht, rfl⟩
        exact ⟨s, t, ⟨lt_trans (by exact_mod_cast ha_J) ht.1, lt_trans ht.2 (by exact_mod_cast hbJ)⟩, rfl⟩
      constructor
      · rintro ⟨hpV, hpnotS⟩
        have hpnotS' : p ∉ S' := fun h => hpnotS h.1
        rcases (Set.ext_iff.mp hcovJ p).mp ⟨hVsubJ hpV, hpnotS'⟩ with hA | hB
        · exact Or.inl ⟨hpV, hA⟩
        · exact Or.inr ⟨hpV, hB⟩
      · rintro (⟨hpV, hA⟩ | ⟨hpV, hB⟩)
        · exact ⟨hpV, fun hpS => (hcovJ.symm ▸ Set.mem_union_left BJ hA).2 ⟨hpS, hVsubQ hpV⟩⟩
        · exact ⟨hpV, fun hpS => (hcovJ.symm ▸ Set.mem_union_right AJ hB).2 ⟨hpS, hVsubQ hpV⟩⟩
    have hcl_open (O : Set BH) (hO : IsOpen O) (q : BH) (hqO : q ∈ O) (hqCl : q ∈ closure (secSet V)) :
        q ∈ closure (secSet V ∩ O) := by
      rw [mem_closure_iff]
      intro W hW hqW
      rcases mem_closure_iff.mp hqCl (W ∩ O) (hW.inter hO) ⟨hqW, hqO⟩ with ⟨z, ⟨hzW, hzO⟩, hzV⟩
      exact ⟨z, hzW, hzV, hzO⟩
    rcases secEnds_strip_cases JB u with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
    · refine ⟨hdisjEnds, secSet V ∩ AJ, secSet V ∩ BJ,
        (isOpen_secSet V).inter hAJ, (isOpen_secSet V).inter hBJ,
        hABJ.mono Set.inter_subset_right Set.inter_subset_right, hcovV, ?_, ?_⟩
      · intro p hp0
        rw [hVeq, hE0] at hp0; rcases hp0 with ⟨s, hs, rfl⟩
        exact hcl_open AJ hAJ _ (hEndA s hs)
          (closure_secSet V ▸ secEnds_subset_secClosure V (Or.inl (hVeq.symm ▸ hE0.symm ▸ ⟨s, hs, rfl⟩)))
      · intro p hp1
        rw [hVeq, hE1] at hp1; rcases hp1 with ⟨s, hs, rfl⟩
        exact hcl_open BJ hBJ _ (hEndB s hs)
          (closure_secSet V ▸ secEnds_subset_secClosure V (Or.inr (hVeq.symm ▸ hE1.symm ▸ ⟨s, hs, rfl⟩)))
    · refine ⟨hdisjEnds, secSet V ∩ BJ, secSet V ∩ AJ,
        (isOpen_secSet V).inter hBJ, (isOpen_secSet V).inter hAJ,
        hABJ.symm.mono Set.inter_subset_right Set.inter_subset_right,
        by rw [Set.union_comm]; exact hcovV, ?_, ?_⟩
      · intro p hp0
        rw [hVeq, hE0] at hp0; rcases hp0 with ⟨s, hs, rfl⟩
        exact hcl_open BJ hBJ _ (hEndB s hs)
          (closure_secSet V ▸ secEnds_subset_secClosure V (Or.inl (hVeq.symm ▸ hE0.symm ▸ ⟨s, hs, rfl⟩)))
      · intro p hp1
        rw [hVeq, hE1] at hp1; rcases hp1 with ⟨s, hs, rfl⟩
        exact hcl_open AJ hAJ _ (hEndA s hs)
          (closure_secSet V ▸ secEnds_subset_secClosure V (Or.inr (hVeq.symm ▸ hE1.symm ▸ ⟨s, hs, rfl⟩)))

/-- **General restriction-maximality lemma** (Case 2(ii)(b) final step):
if `Q ∈ G(S)` and `J ∈ G(S ∩ secSet Q)`, then there exists a section `V` with
`secSet V ⊆ secSet J ∩ secSet Q` and `V ∈ G(S)`! -/
theorem exists_inG_subset_inter {S : Set BH} {Q J : Sec}
    (hS : IsClosed S) (hQ : InG S Q) (hJ : InG (S ∩ secSet Q) J) :
    ∃ V : Sec, secSet V ⊆ secSet J ∩ secSet Q ∧ InG S V := by
  by_cases hk : Q.k ≤ J.k
  · exact secSet_inter_same_or_deeper hS hQ hJ hk
  · -- `J.k < Q.k`: pick `p ∈ (S ∩ secSet Q) ∩ secSet J`, take the strip `J' = J.strip w` of depth `Q.k - J.k`!
    have hS'cl : IsClosed (S ∩ secSet Q) := (isSeparating_inter_secSet hS hQ).1.1
    rcases inG_inter_nonempty hS'cl hJ with ⟨p, ⟨_, hpQ⟩, hpJ⟩
    rcases hpJ with ⟨sJ, tJ, htJ, rfl⟩
    let w := prefixOf sJ (Q.k - J.k)
    let J' := J.strip w
    have hJ'inG : InG (S ∩ secSet Q) J' := inG_strip hS'cl hJ w
    have hk' : Q.k ≤ J'.k := by simp [J', Sec.strip, w]; omega
    rcases secSet_inter_same_or_deeper hS hQ hJ'inG hk' with ⟨V, hVsub, hVinG⟩
    exact ⟨V, hVsub.trans (Set.inter_subset_inter_left _ (secSet_strip_subset J w)), hVinG⟩

/-! ### 5. Rudin 1.4(d) Strip Decomposition and Finite-Block Intersection -/

/-- All binary words of length `d` as an explicit finite list. -/
def allBoolWords : ℕ → List (List Bool)
  | 0 => [[]]
  | d + 1 => (allBoolWords d).map (false :: ·) ++ (allBoolWords d).map (true :: ·)

lemma allBoolWords_length {d : ℕ} {w : List Bool} (hw : w ∈ allBoolWords d) : w.length = d := by
  induction d generalizing w with
  | zero => simp only [allBoolWords, List.mem_singleton] at hw; subst hw; rfl
  | succ d ih =>
    simp only [allBoolWords, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

lemma mem_allBoolWords {d : ℕ} {w : List Bool} (hw : w.length = d) : w ∈ allBoolWords d := by
  induction d generalizing w with
  | zero =>
    have := List.eq_nil_of_length_eq_zero hw; subst this; simp [allBoolWords]
  | succ d ih =>
    cases w with
    | nil => simp at hw
    | cons b u =>
      have hu : u.length = d := by simpa using hw
      simp only [allBoolWords, List.mem_append, List.mem_map]
      cases b
      · exact Or.inl ⟨u, ih hu, rfl⟩
      · exact Or.inr ⟨u, ih hu, rfl⟩

lemma exists_mem_allBoolWords_cyl (d : ℕ) (s : CantorSeq) :
    ∃ w ∈ allBoolWords d, s ∈ Cyl w :=
  ⟨prefixOf s d, mem_allBoolWords (prefixOf_length s d), mem_cyl_prefixOf s d⟩

/-- **Rudin 1.4(d) + Lemma 2 strip machinery**:
Given sections `U` and `V`, there is a finite list `Vs` of strips of `V` covering
`secSet U ∩ secSet V` such that for each `Vi ∈ Vs` and every strip `W` of `U` with
`(secSet W ∩ secSet Vi).Nonempty`:
1. There exists a strip `X` of `Vi` whose every strip intersects `W`;
2. For EVERY strip `Y` of `X`, there exists a strip `Z` of `W` such that
   `secSet Z ∩ secSet Vi = secSet Z ∩ secSet Y`. -/
theorem strip_decomp_14d (U V : Sec) :
    ∃ Vs : List Sec,
      (∀ Vi ∈ Vs, ∃ w, Vi = V.strip w) ∧
      (secSet U ∩ secSet V ⊆ ⋃ Vi ∈ Vs, secSet Vi) ∧
      (∀ Vi ∈ Vs, ∀ wu : List Bool,
        (secSet (U.strip wu) ∩ secSet Vi).Nonempty →
        ∃ wx : List Bool,
          (∀ wy : List Bool, ∃ wz : List Bool,
            secSet ((U.strip wu).strip wz) ∩ secSet Vi =
            secSet ((U.strip wu).strip wz) ∩ secSet ((Vi.strip wx).strip wy))) := by
  by_cases hle : V.k ≤ U.k
  · -- Bring `V` up to level `U.k` using all `2^(U.k - V.k)` words of length `d = U.k - V.k`!
    let d := U.k - V.k
    refine ⟨(allBoolWords d).map (fun w => V.strip w), ?_, ?_, ?_⟩
    · intro Vi hVi
      rcases List.mem_map.mp hVi with ⟨w, _, rfl⟩
      exact ⟨w, rfl⟩
    · rintro p ⟨_, hpV⟩
      rcases hpV with ⟨s, t, ht, rfl⟩
      rcases exists_mem_allBoolWords_cyl d s with ⟨w, hw, hsw⟩
      refine Set.mem_iUnion₂.mpr ⟨V.strip w, List.mem_map.mpr ⟨w, hw, rfl⟩, ?_⟩
      rw [secSet_strip]
      exact ⟨s, hsw, t, ht, rfl⟩
    · intro Vi hVi wu hne
      rcases List.mem_map.mp hVi with ⟨w, hw, rfl⟩
      have hlen : w.length = d := allBoolWords_length hw
      have hVk : (V.strip w).k = U.k := by simp [Sec.strip, hlen]; omega
      -- Now `U` and `Vi = V.strip w` are at the EXACT SAME LEVEL `U.k`!!
      -- Take `wx := wu`! Wait: check `secSet ((U.strip wu).strip wz)` vs `secSet ((Vi.strip wx).strip wy)`!
      refine ⟨wu, fun wy => ?_⟩
      refine ⟨wy, ?_⟩
      -- Both sides restrict the level-`U.k` Cantor sequence to `Cyl (stripConcatWord wu wy)`!!
      rw [Sec.strip_strip_eq, Sec.strip_strip_eq]
      let Wc := stripConcatWord wu wy
      ext p
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hpU, hpV⟩
        refine ⟨hpU, ?_⟩
        rw [secSet_strip] at hpU ⊢
        rcases hpU with ⟨sU, hsU, tU, htU, rfl⟩
        rcases hpV with ⟨sV, tV, htV, heq⟩
        -- Since `(V.strip w).k = U.k`, `sU = sV`!
        have h1 : ((Phi^[U.k]) (secPt U sU tU ⟨htU.1.le, htU.2.le⟩)).1 =
            ((Phi^[(V.strip w).k]) (secPt (V.strip w) sV tV ⟨htV.1.le, htV.2.le⟩)).1 := by
          rw [hVk, heq]
        simp only [secPt, uPt, Phi_iter_apply_symm_iter] at h1
        have hsEq : sU = sV := (upperArch_injective h1).1
        subst hsEq
        exact ⟨sU, hsU, tV, htV, heq⟩
      · rintro ⟨hpU, hpY⟩
        exact ⟨hpU, secSet_strip_subset _ _ hpY⟩
  · -- `U.k < V.k`: take the singleton list `[V]`!!
    have hlt : U.k < V.k := not_le.mp hle
    let d := V.k - U.k
    refine ⟨[V], ?_, ?_, ?_⟩
    · intro Vi hVi
      simp only [List.mem_singleton] at hVi; subst hVi
      exact ⟨[], (Sec.strip_nil Vi).symm⟩
    · intro p hp
      exact Set.mem_iUnion₂.mpr ⟨V, List.mem_singleton.mpr rfl, hp.2⟩
    · intro Vi hVi wu hne
      simp only [List.mem_singleton] at hVi; subst hVi
      -- Pick a witness `p ∈ secSet (U.strip wu) ∩ secSet Vi`!
      rcases hne with ⟨p, hpU, hpV⟩
      rw [secSet_strip] at hpU
      rcases hpU with ⟨sU, hsU, tU, htU, rfl⟩
      rcases hpV with ⟨sV, tV, htV, heq⟩
      -- Note `Phi^[d] (uPt sU tU) = uPt sV tV`!
      have hdEq : ((Phi^[d]) (uPt sU tU ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩)).1 =
          upperArch sV tV := by
        have h1 := congrArg (fun q : BH => ((Phi^[Vi.k]) q).1) heq
        have hL : ((Phi^[Vi.k]) (secPt U sU tU ⟨htU.1.le, htU.2.le⟩)).1 =
            ((Phi^[d]) (uPt sU tU ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩)).1 := by
          unfold secPt
          rw [show Vi.k = d + U.k by omega, Function.iterate_add_apply,
            Phi_iter_apply_symm_iter]
        have hR : ((Phi^[Vi.k]) (secPt Vi sV tV ⟨htV.1.le, htV.2.le⟩)).1 = upperArch sV tV := by
          simp [secPt, uPt]
        exact hL.symm.trans (h1.trans hR)
      -- Let `pref = prefixOf sU d`! Then `psi^[d] sU = sV`!
      have hpsi : psi^[d] sU = sV := by
        have hiter := Phi_iter_upperArch (mem_cyl_prefixOf sU d)
          ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩
        rw [prefixOf_length] at hiter
        exact (upperArch_injective (hiter.symm.trans hdEq)).1
      -- Take `wx := []` (if `wu.length ≤ d`), or `wx := prefixOf sV (wu.length - d)`!
      -- Actually, even simpler: take `wx := prefixOf sV wu.length` (ANY prefix of `sV` works, wait:
      -- we want for EVERY `wy`, a `wz` such that `Cyl (stripConcatWord wu wz) ⊆ Cyl (pref ++ flipped (stripConcatWord wx wy))`!!).
      -- Check: since `sU ∈ Cyl wu` AND `sU ∈ Cyl (prefixOf sU d)`, take `m := max wu.length d` and `u0 := prefixOf sU m`!
      -- Notice `wu <+: u0`, so `u0 = wu ++ r` for some `r`!
      -- Wait: `sU ∈ Cyl u0` has `psi^[d] sU = sV`!
      -- Take `wx := prefixOf sV (m - d)`!!
      -- Wait: for ANY `wy : List Bool`:
      -- Let `vtarget := stripConcatWord wx wy`!
      -- Since `d ≤ m` and `u0 = prefixOf sU m`:
      -- `s ∈ Cyl (prefixOf sU d ++ flip(vtarget))` implies `psi^[d] s ∈ Cyl vtarget`!!
      -- Wait: we ALSO need `s ∈ Cyl wu`! Does `prefixOf sU d ++ flip(vtarget)` extend `wu`?!
      -- YES!! Because `wx = prefixOf sV (m - d)` starts with the `(m - d)` bits of `sV = psi^[d] sU`,
      -- so `prefixOf sU d ++ flip(wx)` LITERALLY EQUALS `prefixOf sU m = u0`, which EXTENDS `wu`!!
      let m := max wu.length d
      let wx := prefixOf sV (m - d)
      refine ⟨wx, fun wy => ?_⟩
      let vtarget := stripConcatWord wx wy
      let pre := prefixOf sU d
      let wfull := pre ++ match pre.getLast? with | none => vtarget | some b => flipWord b vtarget
      -- Verify `wu <+: wfull`!
      have hwu_pre : wu <+: wfull := by
        -- First check `prefixOf sU m <+: wfull`!
        have hm_pre : prefixOf sU m <+: wfull := by
          -- `sU ∈ Cyl (prefixOf sU d)` and `psi^[d] sU = sV ∈ Cyl wx`!
          have hsU_wx : sU ∈ Cyl (pre ++ match pre.getLast? with | none => wx | some b => flipWord b wx) := by
            have := (psi_iterate_mem_cyl_iff (mem_cyl_prefixOf sU d)).mp
              (by rw [prefixOf_length, hpsi]; exact mem_cyl_prefixOf sV (m - d))
            exact this
          have hlen_eq : (pre ++ match pre.getLast? with | none => wx | some b => flipWord b wx).length = m := by
            simp only [List.length_append, pre, prefixOf_length]
            cases pre.getLast? <;> simp only [wx, prefixOf_length, flipWord, List.length_map] <;> omega
          have heq_m : prefixOf sU m = pre ++ match pre.getLast? with | none => wx | some b => flipWord b wx := by
            rw [← hlen_eq]
            exact (mem_cyl_iff_prefixOf.mp hsU_wx)
          rw [heq_m]
          -- `wx <+: vtarget` implies `flipWord b wx <+: flipWord b vtarget`!
          have hwx_vt : wx <+: vtarget := ⟨_, rfl⟩
          rcases hwx_vt with ⟨tail, htail⟩
          cases hlast : pre.getLast? with
          | none => exact ⟨tail, by simp [wfull, hlast, htail, List.append_assoc]⟩
          | some b =>
            refine ⟨flipWord b tail, ?_⟩
            simp [wfull, hlast, ← htail, flipWord, List.map_append, List.append_assoc]
        have hwu_m : wu <+: prefixOf sU m := by
          have hsub : Cyl (prefixOf sU m) ⊆ Cyl wu := by
            rcases cyl_dichotomy (prefixOf sU m) wu with hd | hsub | hsub
            · exact (Set.disjoint_left.mp hd (mem_cyl_prefixOf sU m) hsU).elim
            · exact hsub
            · have hle' := (cyl_subset_iff_prefix.mp hsub).length_le
              rw [prefixOf_length] at hle'
              have heq' : wu.length = m := le_antisymm (le_max_left _ _) hle'
              have : prefixOf sU m = wu := by rw [← heq']; exact mem_cyl_iff_prefixOf.mp hsU
              rw [this]
          exact cyl_subset_iff_prefix.mp hsub
        exact hwu_m.trans hm_pre
      rcases hwu_pre with ⟨tail_u, htail_u⟩
      -- Convert `wfull = wu ++ tail_u` into `stripConcatWord wu wz = wfull`!
      let wz := match wu.getLast? with | none => tail_u | some b => flipWord b tail_u
      have hwz_eq : stripConcatWord wu wz = wfull := by
        unfold stripConcatWord wz
        cases hlast : wu.getLast? with
        | none => exact htail_u
        | some b =>
          dsimp only
          have hff : flipWord b (flipWord b tail_u) = tail_u := by
            unfold flipWord; rw [List.map_map]
            have : (fun x => xor b (xor b x)) = id := by funext x; cases b <;> cases x <;> rfl
            simp [Function.comp_def]
          rw [hff]; exact htail_u
      refine ⟨wz, ?_⟩
      rw [Sec.strip_strip_eq, Sec.strip_strip_eq, hwz_eq]
      ext q
      simp only [Set.mem_inter_iff]
      constructor
      · rintro ⟨hqW, hqV⟩
        refine ⟨hqW, ?_⟩
        rw [secSet_strip] at hqW ⊢
        rcases hqW with ⟨sq, hsq, tq, htq, rfl⟩
        rcases hqV with ⟨sqV, tqV, htqV, heqq⟩
        have hsq_pre : sq ∈ Cyl pre := cyl_append_subset pre _ hsq
        have hpsi_q : psi^[d] sq ∈ Cyl vtarget := by
          have := (psi_iterate_mem_cyl_iff hsq_pre).mpr hsq
          rwa [prefixOf_length] at this
        -- Show `psi^[d] sq = sqV`!
        have hpsi_eq : psi^[d] sq = sqV := by
          have h1 := congrArg (fun r : BH => ((Phi^[Vi.k]) r).1) heqq
          have hL : ((Phi^[Vi.k]) (secPt U sq tq ⟨htq.1.le, htq.2.le⟩)).1 =
              upperArch (psi^[d] sq) (iterAngle pre tq) := by
            unfold secPt
            rw [show Vi.k = d + U.k by omega, Function.iterate_add_apply,
              Phi_iter_apply_symm_iter]
            simpa [pre, prefixOf_length] using Phi_iter_upperArch hsq_pre
              ⟨le_trans U.ha_real.le htq.1.le, le_trans htq.2.le U.hb_real.le⟩
          have hR : ((Phi^[Vi.k]) (secPt Vi sqV tqV ⟨htqV.1.le, htqV.2.le⟩)).1 = upperArch sqV tqV := by
            simp [secPt, uPt]
          rw [hL, hR] at h1
          exact (upperArch_injective h1).1
        rw [hpsi_eq] at hpsi_q
        exact ⟨sqV, hpsi_q, tqV, htqV, heqq⟩
      · rintro ⟨hqW, hqY⟩
        exact ⟨hqW, secSet_strip_subset _ _ hqY⟩

/-- **Finite-block decomposition of `secSet X ∩ secSet U`** (used in Case 2(ii)(b)):
For any two sections `X` and `U`, there exist finitely many blocks `Q₁, ..., Qᵣ` of `X`
(or if `X.k < U.k`, finitely many strips `X_w` of `X` each having at most one block `Q_w`)
such that `secSet X ∩ secSet U = ⋃ Q ∈ Qs, secSet Q`, where every `Q ∈ Qs` is a box of `X`
with `secSet Q ⊆ secSet U`! -/
theorem sec_inter_finite_boxes (X U : Sec) :
    ∃ Qs : List Sec,
      (∀ Q ∈ Qs, ∃ (w : List Bool) (a' b' : ℚ) (ha' : X.a ≤ a') (hab' : a' < b') (hb' : b' ≤ X.b),
        Q = X.box w a' b' ha' hab' hb') ∧
      (secSet X ∩ secSet U = ⋃ Q ∈ Qs, secSet Q) := by
  by_cases hk : U.k ≤ X.k
  · -- `U.k ≤ X.k`: `secSet X ∩ secSet U` is a FINITE union of blocks `(X.block a' b')` (with `w = []`)!
    let d := X.k - U.k
    let allWords : List (List Bool) := allBoolWords d
    have hwords_len : ∀ w ∈ allWords, w.length = d := fun _ hw => allBoolWords_length hw
    have hmem_words : ∀ w : List Bool, w.length = d → w ∈ allWords := fun _ hw => mem_allBoolWords hw
    let mkOpt : List Bool → Option Sec := fun w =>
      let a' := max X.a (shrinkBounds w U.a U.b).1
      let b' := min X.b (shrinkBounds w U.a U.b).2
      if h : a' < b' then some (X.box [] a' b' (le_max_left _ _) h (min_le_left _ _))
      else none
    refine ⟨allWords.filterMap mkOpt, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_filterMap.mp hQ with ⟨w, _, hmk⟩
      dsimp only [mkOpt] at hmk
      split_ifs at hmk with h
      injection hmk with hQeq; subst hQeq
      exact ⟨[], _, _, le_max_left _ _, h, min_le_left _ _, rfl⟩
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_iUnion, List.mem_filterMap]
      constructor
      · rintro ⟨hpX, hpU⟩
        rcases hpX with ⟨sX, tX, htX, rfl⟩
        rw [mem_secSet_iff] at hpU
        rcases hpU with ⟨sU, tU, htU, hUeq⟩
        let w := prefixOf sU d
        have hw : w ∈ allWords := hmem_words w (prefixOf_length sU d)
        have hteq : tX = iterAngle w tU := by
          have h1 : ((Phi^[X.k]) (secPt X sX tX ⟨htX.1.le, htX.2.le⟩)).1 = upperArch sX tX := by
            simp [secPt, uPt]
          have h2 : ((Phi^[X.k]) (secPt X sX tX ⟨htX.1.le, htX.2.le⟩)).1 =
              upperArch (psi^[d] sU) (iterAngle w tU) := by
            rw [show X.k = d + U.k by omega, Function.iterate_add_apply]
            have hq' : (Phi^[U.k]) (secPt X sX tX ⟨htX.1.le, htX.2.le⟩) =
                uPt sU tU ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩ :=
              Subtype.ext hUeq
            rw [hq']
            simpa [w, prefixOf_length] using Phi_iter_upperArch (mem_cyl_prefixOf sU d)
              ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩
          exact (upperArch_injective (h1.symm.trans h2)).2
        have htW : tX ∈ Set.Ioo ((shrinkBounds w U.a U.b).1 : ℝ) ((shrinkBounds w U.a U.b).2 : ℝ) := by
          rw [← iterAngle_image_Ioo_shrinkBounds w U.hab]; exact ⟨tU, htU, hteq.symm⟩
        have hlt : max X.a (shrinkBounds w U.a U.b).1 < min X.b (shrinkBounds w U.a U.b).2 := by
          have h1 : ((max X.a (shrinkBounds w U.a U.b).1 : ℚ) : ℝ) < tX := by
            push_cast; exact max_lt htX.1 htW.1
          have h2 : tX < ((min X.b (shrinkBounds w U.a U.b).2 : ℚ) : ℝ) := by
            push_cast; exact lt_min htX.2 htW.2
          exact_mod_cast (h1.trans h2)
        refine ⟨X.box [] _ _ (le_max_left _ _) hlt (min_le_left _ _), ⟨w, hw, by
          dsimp only [mkOpt]; simp only [hlt, ↓reduceDIte]⟩, ?_⟩
        rw [secSet_box]
        refine ⟨sX, cyl_nil.symm ▸ Set.mem_univ sX, tX, ⟨?_, ?_⟩, rfl⟩
        · push_cast; exact max_lt htX.1 htW.1
        · push_cast; exact lt_min htX.2 htW.2
      · rintro ⟨Q, ⟨w, hw, hmk⟩, hpQ⟩
        dsimp only [mkOpt] at hmk
        split_ifs at hmk with h
        injection hmk with hQeq; subst hQeq
        rw [secSet_box] at hpQ
        rcases hpQ with ⟨sX, _, tX, htX, rfl⟩
        have htX_X : tX ∈ Set.Ioo (X.a : ℝ) (X.b : ℝ) := by
          push_cast at htX
          exact ⟨lt_of_le_of_lt (le_max_left _ _) htX.1, lt_of_lt_of_le htX.2 (min_le_left _ _)⟩
        have htX_W : tX ∈ Set.Ioo ((shrinkBounds w U.a U.b).1 : ℝ) ((shrinkBounds w U.a U.b).2 : ℝ) := by
          push_cast at htX
          exact ⟨lt_of_le_of_lt (le_max_right _ _) htX.1, lt_of_lt_of_le htX.2 (min_le_right _ _)⟩
        refine ⟨⟨sX, tX, htX_X, rfl⟩, ?_⟩
        rw [← iterAngle_image_Ioo_shrinkBounds w U.hab] at htX_W
        rcases htX_W with ⟨tU, htU, rfl⟩
        rw [mem_secSet_iff]
        let sU := liftWord w sX
        refine ⟨sU, tU, htU, ?_⟩
        have htUIcc : tU ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩
        have h1 : (Phi^[d]) (uPt sU tU htUIcc) = uPt sX (iterAngle w tU)
            ⟨le_trans X.ha_real.le htX_X.1.le, le_trans htX_X.2.le X.hb_real.le⟩ := by
          apply Subtype.ext
          have hiter := Phi_iter_upperArch (liftWord_mem_cyl w sX) htUIcc
          rw [psi_iterate_liftWord, hwords_len w hw] at hiter
          exact hiter
        have h2 : (Phi^[d]) ((Phi^[U.k]) (secPt X sX (iterAngle w tU) ⟨htX_X.1.le, htX_X.2.le⟩)) = (Phi^[d]) (uPt sU tU htUIcc) := by
          rw [← Function.iterate_add_apply, show d + U.k = X.k by omega, h1]
          apply Subtype.ext; simp [secPt, uPt]
        exact congrArg Subtype.val ((Phi.bijective.iterate d).1 h2)
  · -- `X.k < U.k`: split `X` into `2^(U.k - X.k)` strips of depth `d = U.k - X.k`!
    have hlt : X.k < U.k := not_le.mp hk
    let d := U.k - X.k
    let allWords : List (List Bool) := allBoolWords d
    have hwords_len : ∀ w ∈ allWords, w.length = d := fun _ hw => allBoolWords_length hw
    have hcovWords : ∀ s : CantorSeq, ∃ w ∈ allWords, s ∈ Cyl w := exists_mem_allBoolWords_cyl d
    -- For each `w ∈ allWords`, the inverse of `iterAngleQ w` maps `(max (Xw.a) U.a, min (Xw.b) U.b)` back to a subinterval `(a'_w, b'_w) ⊆ (X.a, X.b)`!
    -- Even easier: compute `a'_w, b'_w` directly via the affine formula for `iterAngleQ w`!
    have hex_inv (w : List Bool) (q : ℚ) : ∃ r : ℚ, iterAngleQ w r = q := by
      induction n : w.length generalizing w q with
      | zero =>
        have hw := List.eq_nil_of_length_eq_zero n; subst hw; exact ⟨q, by simp⟩
      | succ k ih =>
        cases w with
        | nil => simp at n
        | cons b w' =>
          have hn : w'.length = k := by simpa using n
          cases b
          · rcases ih w' q hn with ⟨r, hr⟩
            exact ⟨3 * r, by rw [iterAngleQ_cons_false]; simpa [mul_div_cancel_left₀ _ (by norm_num : (3 : ℚ) ≠ 0)] using hr⟩
          · rcases ih (w'.map (!·)) q (by simpa using hn) with ⟨r, hr⟩
            exact ⟨3 * (1 - r), by
              rw [iterAngleQ_cons_true]
              have h1 : 1 - 3 * (1 - r) / 3 = r := by ring
              rwa [h1]⟩
    -- Build `Qs` noncomputably using `Classical.choose` on each `w ∈ allWords` where `Xw` meets `U`!
    classical
    let mkOpt : List Bool → Option Sec := fun w =>
      let Xw := X.strip w
      let lo := max Xw.a U.a
      let hi := min Xw.b U.b
      if h : lo < hi then
        let r1 := Classical.choose (hex_inv w lo)
        let r2 := Classical.choose (hex_inv w hi)
        let a' := min r1 r2
        let b' := max r1 r2
        if hbox : X.a ≤ a' ∧ a' < b' ∧ b' ≤ X.b then
          some (X.box w a' b' hbox.1 hbox.2.1 hbox.2.2)
        else none
      else none
    -- Verify the `hbox` condition ALWAYS holds whenever `lo < hi`!
    have hbox_holds (w : List Bool) (h : max (X.strip w).a U.a < min (X.strip w).b U.b) :
        let lo := max (X.strip w).a U.a
        let hi := min (X.strip w).b U.b
        let r1 := Classical.choose (hex_inv w lo)
        let r2 := Classical.choose (hex_inv w hi)
        X.a ≤ min r1 r2 ∧ min r1 r2 < max r1 r2 ∧ max r1 r2 ≤ X.b := by
      intro lo hi r1 r2
      have hr1 : iterAngleQ w r1 = lo := Classical.choose_spec (hex_inv w lo)
      have hr2 : iterAngleQ w r2 = hi := Classical.choose_spec (hex_inv w hi)
      have hne : r1 ≠ r2 := fun heq => h.ne (by change lo = hi; rw [← hr1, ← hr2, heq])
      have hin (r : ℚ) (hr : iterAngleQ w r ∈ Set.Icc (X.strip w).a (X.strip w).b) :
          r ∈ Set.Icc X.a X.b := by
        have h1 : iterAngle w (r : ℝ) ∈ Set.Icc ((shrinkBounds w X.a X.b).1 : ℝ) ((shrinkBounds w X.a X.b).2 : ℝ) := by
          rw [iterAngle_cast]; exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
        rw [← iterAngle_image_Icc_shrinkBounds w X.hab.le] at h1
        rcases h1 with ⟨t, ht, hteq⟩
        have : (r : ℝ) = t := iterAngle_injective w hteq.symm
        rw [← this] at ht
        exact ⟨by exact_mod_cast ht.1, by exact_mod_cast ht.2⟩
      have hlo_in : lo ∈ Set.Icc (X.strip w).a (X.strip w).b :=
        ⟨le_max_left _ _, le_trans h.le (min_le_left _ _)⟩
      have hhi_in : hi ∈ Set.Icc (X.strip w).a (X.strip w).b :=
        ⟨le_trans (le_max_left _ _) h.le, min_le_left _ _⟩
      have hr1_in := hin r1 (hr1 ▸ hlo_in)
      have hr2_in := hin r2 (hr2 ▸ hhi_in)
      exact ⟨le_min hr1_in.1 hr2_in.1, min_lt_max.mpr hne, max_le hr1_in.2 hr2_in.2⟩
    refine ⟨allWords.filterMap mkOpt, ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_filterMap.mp hQ with ⟨w, _, hmk⟩
      dsimp only [mkOpt] at hmk
      split_ifs at hmk with h hbox
      injection hmk with hQeq; subst hQeq
      exact ⟨w, _, _, hbox.1, hbox.2.1, hbox.2.2, rfl⟩
    · ext p
      simp only [Set.mem_inter_iff, Set.mem_iUnion, List.mem_filterMap]
      constructor
      · rintro ⟨hpX, hpU⟩
        rcases hpX with ⟨sX, tX, htX, rfl⟩
        rcases hcovWords sX with ⟨w, hw, hsXw⟩
        have hwlen : w.length = d := hwords_len w hw
        have hXk : (X.strip w).k = U.k := by simp [Sec.strip, hwlen]; omega
        -- `t' := iterAngle w tX` lies in `(Xw.a, Xw.b) ∩ (U.a, U.b)`!
        have ht'_Xw : iterAngle w tX ∈ Set.Ioo ((X.strip w).a : ℝ) ((X.strip w).b : ℝ) := by
          change iterAngle w tX ∈ Set.Ioo ((shrinkBounds w X.a X.b).1 : ℝ) ((shrinkBounds w X.a X.b).2 : ℝ)
          rw [← iterAngle_image_Ioo_shrinkBounds w X.hab]; exact ⟨tX, htX, rfl⟩
        have ht'_U : iterAngle w tX ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ) := by
          rw [mem_secSet_iff] at hpU
          rcases hpU with ⟨sU, tU, htU, hUeq⟩
          have h1 : ((Phi^[U.k]) (secPt X sX tX ⟨htX.1.le, htX.2.le⟩)).1 =
              upperArch (psi^[d] sX) (iterAngle w tX) := by
            unfold secPt
            rw [show U.k = d + X.k by omega, Function.iterate_add_apply,
              Phi_iter_apply_symm_iter]
            simpa [hwlen] using Phi_iter_upperArch hsXw
              ⟨le_trans X.ha_real.le htX.1.le, le_trans htX.2.le X.hb_real.le⟩
          rw [h1] at hUeq
          exact (upperArch_injective hUeq).2 ▸ htU
        have hlo_lt_hi : max (X.strip w).a U.a < min (X.strip w).b U.b := by
          have h1 : ((max (X.strip w).a U.a : ℚ) : ℝ) < iterAngle w tX := by
            push_cast; exact max_lt ht'_Xw.1 ht'_U.1
          have h2 : iterAngle w tX < ((min (X.strip w).b U.b : ℚ) : ℝ) := by
            push_cast; exact lt_min ht'_Xw.2 ht'_U.2
          exact_mod_cast (h1.trans h2)
        have hbox := hbox_holds w hlo_lt_hi
        let lo := max (X.strip w).a U.a
        let hi := min (X.strip w).b U.b
        let r1 := Classical.choose (hex_inv w lo)
        let r2 := Classical.choose (hex_inv w hi)
        refine ⟨X.box w (min r1 r2) (max r1 r2) hbox.1 hbox.2.1 hbox.2.2,
          ⟨w, hw, by dsimp only [mkOpt]; simp [hlo_lt_hi, hbox]; rfl⟩, ?_⟩
        rw [secSet_box]
        refine ⟨sX, hsXw, tX, ?_, rfl⟩
        -- Show `tX ∈ (min r1 r2, max r1 r2)` using `iterAngle_image_Ioo`!
        have hhr1 : iterAngle w (r1 : ℝ) = (lo : ℝ) := by
          rw [iterAngle_cast, Classical.choose_spec (hex_inv w lo)]
        have hhr2 : iterAngle w (r2 : ℝ) = (hi : ℝ) := by
          rw [iterAngle_cast, Classical.choose_spec (hex_inv w hi)]
        have himg : iterAngle w '' Set.Ioo ((min r1 r2 : ℚ) : ℝ) ((max r1 r2 : ℚ) : ℝ) =
            Set.Ioo (lo : ℝ) (hi : ℝ) := by
          rw [iterAngle_image_Ioo w (by exact_mod_cast hbox.2.1 : ((min r1 r2 : ℚ) : ℝ) < (max r1 r2 : ℚ))]
          rcases le_total r1 r2 with hle | hle
          · simp only [min_eq_left hle, max_eq_right hle, hhr1, hhr2,
              min_eq_left (by exact_mod_cast hlo_lt_hi.le : (lo : ℝ) ≤ hi),
              max_eq_right (by exact_mod_cast hlo_lt_hi.le : (lo : ℝ) ≤ hi)]
          · simp only [min_eq_right hle, max_eq_left hle, hhr1, hhr2,
              min_eq_right (by exact_mod_cast hlo_lt_hi.le : (lo : ℝ) ≤ hi),
              max_eq_left (by exact_mod_cast hlo_lt_hi.le : (lo : ℝ) ≤ hi)]
        have htX_lo_hi : iterAngle w tX ∈ Set.Ioo (lo : ℝ) (hi : ℝ) := by
          dsimp only [lo, hi]; push_cast; exact ⟨max_lt ht'_Xw.1 ht'_U.1, lt_min ht'_Xw.2 ht'_U.2⟩
        rw [← himg] at htX_lo_hi
        rcases htX_lo_hi with ⟨t', ht', heq'⟩
        exact (iterAngle_injective w heq') ▸ ht'
      · rintro ⟨Q, ⟨w, hw, hmk⟩, hpQ⟩
        dsimp only [mkOpt] at hmk
        split_ifs at hmk with h hbox
        injection hmk with hQeq; subst hQeq
        rw [secSet_box] at hpQ
        rcases hpQ with ⟨sX, hsXw, tX, htX, rfl⟩
        have hwlen : w.length = d := hwords_len w hw
        have htX_X : tX ∈ Set.Ioo (X.a : ℝ) (X.b : ℝ) :=
          ⟨lt_of_le_of_lt (by exact_mod_cast hbox.1) htX.1,
           lt_of_lt_of_le htX.2 (by exact_mod_cast hbox.2.2)⟩
        refine ⟨⟨sX, tX, htX_X, rfl⟩, ?_⟩
        let lo := max (X.strip w).a U.a
        let hi := min (X.strip w).b U.b
        let r1 := Classical.choose (hex_inv w lo)
        let r2 := Classical.choose (hex_inv w hi)
        have hhr1 : iterAngle w (r1 : ℝ) = (lo : ℝ) := by
          rw [iterAngle_cast, Classical.choose_spec (hex_inv w lo)]
        have hhr2 : iterAngle w (r2 : ℝ) = (hi : ℝ) := by
          rw [iterAngle_cast, Classical.choose_spec (hex_inv w hi)]
        have ht'_mem : iterAngle w tX ∈ Set.Ioo (lo : ℝ) (hi : ℝ) := by
          have himg : iterAngle w '' Set.Ioo ((min r1 r2 : ℚ) : ℝ) ((max r1 r2 : ℚ) : ℝ) =
              Set.Ioo (lo : ℝ) (hi : ℝ) := by
            rw [iterAngle_image_Ioo w (by exact_mod_cast hbox.2.1 : ((min r1 r2 : ℚ) : ℝ) < (max r1 r2 : ℚ))]
            rcases le_total r1 r2 with hle | hle
            · simp only [min_eq_left hle, max_eq_right hle, hhr1, hhr2,
                min_eq_left (by exact_mod_cast h.le : (lo : ℝ) ≤ hi),
                max_eq_right (by exact_mod_cast h.le : (lo : ℝ) ≤ hi)]
            · simp only [min_eq_right hle, max_eq_left hle, hhr1, hhr2,
                min_eq_right (by exact_mod_cast h.le : (lo : ℝ) ≤ hi),
                max_eq_left (by exact_mod_cast h.le : (lo : ℝ) ≤ hi)]
          rw [← himg]; exact ⟨tX, htX, rfl⟩
        have ht'_U : iterAngle w tX ∈ Set.Ioo (U.a : ℝ) (U.b : ℝ) := by
          dsimp only [lo, hi] at ht'_mem; push_cast at ht'_mem
          exact ⟨lt_of_le_of_lt (le_max_right _ _) ht'_mem.1,
            lt_of_lt_of_le ht'_mem.2 (min_le_right _ _)⟩
        rw [mem_secSet_iff]
        refine ⟨psi^[d] sX, iterAngle w tX, ht'_U, ?_⟩
        unfold secPt
        rw [show U.k = d + X.k by omega, Function.iterate_add_apply,
          Phi_iter_apply_symm_iter]
        simpa [hwlen] using Phi_iter_upperArch hsXw
          ⟨le_trans X.ha_real.le htX_X.1.le, le_trans htX_X.2.le X.hb_real.le⟩

end Erdos910
