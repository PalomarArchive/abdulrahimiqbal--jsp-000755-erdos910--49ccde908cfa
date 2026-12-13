module

public import Erdos910.RudinLemmas

/-!
# Rudin (1958) Transfinite Construction and Main Theorems (`Erdos910`)

This module completes the formalization of M. E. Rudin's 1958 theorem (*Fund. Math.* 46, 15–24),
establishing:
1. `Erdos910.erdos_910.variants.rudin_CH`: Under `ℵ₁ = 𝔠`, there exists a connected nontrivial
   subset `M ⊆ EuclideanSpace ℝ (Fin 2)` such that every connected nontrivial subset `N ⊆ M`
   has countable complement `M \ N`.
2. `Erdos910.erdos_910_rudin_card_connected`: Under `ℵ₁ = 𝔠`, such an `M` has at most `𝔠`
   connected nontrivial subsets.
3. `Erdos910.erdos_910_dim1_positive`: In ZFC, every connected nontrivial subset of
   `EuclideanSpace ℝ (Fin 1)` contains a connected nontrivial subset not homeomorphic to it.
-/

@[expose] public section

open scoped Topology Cardinal

namespace Erdos910

/-! ### 1. Cardinality Bounds on `BH`, `GoodB`, and `GoodS` -/

/-- Rudin's family `𝐁`: countable subsets of `BH` meeting each composant in at most one point. -/
def GoodB : Set (Set BH) :=
  { B | B.Countable ∧ ∀ x ∈ B, ∀ y ∈ B, y ∈ composant x → y = x }

/-- Rudin's family `𝐒`: good separating sets of `BH` (from Lemma 4). -/
def GoodS : Set (Set BH) :=
  { S | IsGoodSeparating S }

lemma continuum_power_aleph0 : (𝔠 : Cardinal) ^ (ℵ₀ : Cardinal) = 𝔠 := by
  rw [← Cardinal.two_power_aleph0, ← Cardinal.power_mul,
    Cardinal.mul_eq_self (le_refl ℵ₀)]

lemma mk_euclidean2_le_continuum : Cardinal.mk (EuclideanSpace ℝ (Fin 2)) ≤ 𝔠 := by
  have hinj : Function.Injective (fun x : EuclideanSpace ℝ (Fin 2) => (px x, py x)) := by
    intro x y h
    simp only [Prod.mk.injEq] at h
    rw [← pt2_eta x, ← pt2_eta y, h.1, h.2]
  calc Cardinal.mk (EuclideanSpace ℝ (Fin 2))
      ≤ Cardinal.mk (ℝ × ℝ) := Cardinal.mk_le_of_injective hinj
    _ = 𝔠 * 𝔠 := by rw [Cardinal.mk_prod, Cardinal.mk_real, Cardinal.lift_id]
    _ = 𝔠 := Cardinal.mul_eq_self Cardinal.aleph0_le_continuum

lemma mk_BH_le_continuum : Cardinal.mk BH ≤ 𝔠 :=
  (Cardinal.mk_le_of_injective Subtype.val_injective).trans mk_euclidean2_le_continuum

lemma mk_countable_subsets_le_continuum {α : Type} (hα : Cardinal.mk α ≤ 𝔠) :
    Cardinal.mk { s : Set α | s.Countable } ≤ 𝔠 := by
  let f : Option (ℕ → α) → Set α := fun o => match o with
    | none => ∅
    | some g => Set.range g
  have hcov : { s : Set α | s.Countable } ⊆ Set.range f := by
    intro s hs
    by_cases hne : s.Nonempty
    · rcases hs.exists_eq_range hne with ⟨g, hg⟩
      exact ⟨some g, hg.symm⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨none, hne.symm⟩
  have hle1 : Cardinal.mk { s : Set α | s.Countable } ≤ Cardinal.mk (Option (ℕ → α)) := by
    refine (Cardinal.mk_le_mk_of_subset hcov).trans ?_
    exact Cardinal.mk_range_le
  have hle2 : Cardinal.mk (Option (ℕ → α)) ≤ 𝔠 := by
    rw [Cardinal.mk_option, Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
    have hpow : Cardinal.mk α ^ (ℵ₀ : Cardinal) ≤ 𝔠 := by
      calc Cardinal.mk α ^ (ℵ₀ : Cardinal)
          ≤ 𝔠 ^ (ℵ₀ : Cardinal) := Cardinal.power_le_power_right hα
        _ = 𝔠 := continuum_power_aleph0
    calc Cardinal.mk α ^ (ℵ₀ : Cardinal) + 1
        ≤ 𝔠 + 𝔠 := add_le_add hpow (le_trans (by norm_num) Cardinal.aleph0_le_continuum)
      _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_le_continuum
  exact hle1.trans hle2

lemma mk_GoodB_le_continuum : Cardinal.mk GoodB ≤ 𝔠 := by
  have hsub : GoodB ⊆ { s : Set BH | s.Countable } := fun _ h => h.1
  exact (Cardinal.mk_le_mk_of_subset hsub).trans
    (mk_countable_subsets_le_continuum mk_BH_le_continuum)

lemma mk_closed_BH_le_continuum : Cardinal.mk { S : Set BH | IsClosed S } ≤ 𝔠 := by
  rcases TopologicalSpace.exists_countable_basis BH with ⟨Btop, hBcount, _, hBbasis⟩
  let φ : { S : Set BH | IsClosed S } → Set Btop :=
    fun S => { U : Btop | U.1 ⊆ S.1ᶜ }
  have hinj : Function.Injective φ := by
    intro S₁ S₂ heq
    apply Subtype.ext
    rw [← compl_inj_iff]
    have hopen (S : { S : Set BH | IsClosed S }) :
        S.1ᶜ = ⋃ U ∈ φ S, U.1 := by
      ext x; simp only [Set.mem_iUnion, φ, Set.mem_ofPred_eq]
      constructor
      · intro hx
        rcases hBbasis.isOpen_iff.mp S.2.isOpen_compl x hx with ⟨U, hUB, hxU, hUsub⟩
        exact ⟨⟨U, hUB⟩, hUsub, hxU⟩
      · rintro ⟨U, hUsub, hxU⟩
        exact hUsub hxU
    rw [hopen S₁, hopen S₂, heq]
  have hBcard : Cardinal.mk Btop ≤ ℵ₀ :=
    Cardinal.mk_le_aleph0_iff.mpr (Set.countable_coe_iff.mpr hBcount)
  calc Cardinal.mk { S : Set BH | IsClosed S }
      ≤ Cardinal.mk (Set Btop) := Cardinal.mk_le_of_injective hinj
    _ = 2 ^ Cardinal.mk Btop := Cardinal.mk_set
    _ ≤ 2 ^ (ℵ₀ : Cardinal) := Cardinal.power_le_power_left (by norm_num) hBcard
    _ = 𝔠 := Cardinal.two_power_aleph0

lemma mk_GoodS_le_continuum : Cardinal.mk GoodS ≤ 𝔠 := by
  have hsub : GoodS ⊆ { S : Set BH | IsClosed S } := fun _ h => h.1
  exact (Cardinal.mk_le_mk_of_subset hsub).trans mk_closed_BH_le_continuum

lemma mk_GoodB_sum_GoodS_le_continuum : Cardinal.mk (GoodB ⊕ GoodS) ≤ 𝔠 := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  calc Cardinal.mk GoodB + Cardinal.mk GoodS
      ≤ 𝔠 + 𝔠 := add_le_add mk_GoodB_le_continuum mk_GoodS_le_continuum
    _ = 𝔠 := Cardinal.add_eq_self Cardinal.aleph0_le_continuum

/-! ### 2. Case 2(ii)(b) `G(S)`-Avoidability Sublemma -/

/-- Finite pigeonhole lemma on strips: if every strip of `X` meets `S ∩ ⋃ Q ∈ Qs, secSet Q`
for a finite list `Qs`, then some strip `X.strip u` has EVERY strip meeting `S ∩ secSet Q₀`
for a SINGLE `Q₀ ∈ Qs`. -/
lemma exists_strip_all_meet_single_box {S : Set BH} (X : Sec) (Qs : List Sec)
    (hall : ∀ w : List Bool, (secSet (X.strip w) ∩ (S ∩ ⋃ Q ∈ Qs, secSet Q)).Nonempty) :
    ∃ (u : List Bool) (Q₀ : Sec), Q₀ ∈ Qs ∧
      ∀ v : List Bool, (secSet ((X.strip u).strip v) ∩ (S ∩ secSet Q₀)).Nonempty := by
  induction Qs generalizing X with
  | nil =>
    rcases hall [] with ⟨p, _, _, hpU⟩
    simp at hpU
  | cons Q₁ Qs' ih =>
    by_cases hQ₁ : ∀ v : List Bool, (secSet (X.strip v) ∩ (S ∩ secSet Q₁)).Nonempty
    · refine ⟨[], Q₁, List.mem_cons_self .., fun v => ?_⟩
      simpa using hQ₁ v
    · push Not at hQ₁
      rcases hQ₁ with ⟨u₁, hu₁⟩
      have hall' : ∀ w : List Bool,
          (secSet ((X.strip u₁).strip w) ∩ (S ∩ ⋃ Q ∈ Qs', secSet Q)).Nonempty := by
        intro w
        have hmem := hall (stripConcatWord u₁ w)
        rw [← Sec.strip_strip_eq] at hmem
        rcases hmem with ⟨p, hpW, hpS, hpU⟩
        rcases Set.mem_iUnion₂.mp hpU with ⟨Q, hQ, hpQ⟩
        rcases List.mem_cons.mp hQ with rfl | hQ'
        · exfalso
          have : p ∈ secSet (X.strip u₁) ∩ (S ∩ secSet Q) :=
            ⟨secSet_strip_subset _ _ hpW, hpS, hpQ⟩
          rw [hu₁] at this; exact this
        · exact ⟨p, hpW, hpS, Set.mem_iUnion₂.mpr ⟨Q, hQ', hpQ⟩⟩
      rcases ih (X.strip u₁) hall' with ⟨u₂, Q₀, hQ₀, hQ₀all⟩
      refine ⟨stripConcatWord u₁ u₂, Q₀, List.mem_cons_of_mem _ hQ₀, fun v => ?_⟩
      rw [← Sec.strip_strip_eq]
      exact hQ₀all v

/-- **Case 2(ii)(b) key sublemma**: Suppose `W : Sec`, `A, B ⊆ BH`, and for every strip `X = W.strip w`
and every separating set `S'` disjoint from `A` with `InG S' X`, there exists `J ∈ G(S')` disjoint
from `B`. Then for every good separating set `S ∈ 𝐒` disjoint from `A`, the set
`K = secSet W ∩ closure B` is `G(S)`-avoidable! -/
theorem case2iib_isGAvoidable {A B : Set BH} (W : Sec)
    (hfail : ∀ (w : List Bool) (S' : Set BH), IsSeparating S' → Disjoint S' A →
      InG S' (W.strip w) → ∃ J : Sec, InG S' J ∧ Disjoint (secSet J) B)
    {S : Set BH} (hSgood : IsGoodSeparating S) (hSA : Disjoint S A) :
    IsGAvoidable S (secSet W ∩ closure B) := by
  intro U hU
  let K : Set BH := secSet W ∩ closure B
  let S_U : Set BH := S ∩ secSet U
  have hS_U : IsSeparating S_U ∧ InG S_U U := isSeparating_inter_secSet hSgood.1 hU
  by_cases hall : ∀ w : List Bool, ∃ u : List Bool,
      Disjoint (secSet ((W.strip w).strip u)) (K ∩ S_U)
  · -- Subcase A: `rudin_lemma_2` on `S_U` and `W` directly gives `V' ∈ G(S_U)`!
    have hAv : IsGAvoidable S_U K := rudin_lemma_2 hS_U.1.1 W Set.inter_subset_left hall
    rcases hAv U hS_U.2 with ⟨V', hV'sub, hV'inG, hV'disj⟩
    rcases exists_inG_subset_inter hSgood.1 hU hV'inG with ⟨V, hVsub, hVinG⟩
    refine ⟨V, hVsub.trans Set.inter_subset_right, hVinG, ?_⟩
    rw [Set.disjoint_left]
    rintro p ⟨hpS, hpV⟩ hpK
    exact Set.disjoint_left.mp hV'disj ⟨⟨hpS, (hVsub hpV).2⟩, (hVsub hpV).1⟩ hpK
  · -- Subcase B: Some strip `X = W.strip wX` has EVERY strip meeting `K ∩ S_U ⊆ S ∩ secSet U`!
    push Not at hall
    rcases hall with ⟨wX, hwX⟩
    let X : Sec := W.strip wX
    have hXall : ∀ u : List Bool, (secSet (X.strip u) ∩ (S ∩ secSet U)).Nonempty := by
      intro u
      have hne := hwX u
      rw [Set.not_disjoint_iff] at hne
      rcases hne with ⟨p, hpStrip, _, hpS, hpU⟩
      exact ⟨p, hpStrip, hpS, hpU⟩
    -- Decompose `secSet X ∩ secSet U` into finitely many boxes `Qs` of `X`!
    rcases sec_inter_finite_boxes X U with ⟨Qs, hQs_box, hQs_eq⟩
    have hXallQs : ∀ u : List Bool, (secSet (X.strip u) ∩ (S ∩ ⋃ Q ∈ Qs, secSet Q)).Nonempty := by
      intro u
      rcases hXall u with ⟨p, hpStrip, hpS, hpU⟩
      have hpXU : p ∈ secSet X ∩ secSet U := ⟨secSet_strip_subset X u hpStrip, hpU⟩
      rw [hQs_eq] at hpXU
      exact ⟨p, hpStrip, hpS, hpXU⟩
    rcases exists_strip_all_meet_single_box X Qs hXallQs with ⟨u0, Q₀, hQ₀mem, hQ₀all⟩
    rcases hQs_box Q₀ hQ₀mem with ⟨w₀, a₀, b₀, ha₀, hab₀, hb₀, hQ₀eq⟩
    have hQ₀subU : secSet Q₀ ⊆ secSet U := by
      intro p hp
      have hpIn : p ∈ ⋃ Q ∈ Qs, secSet Q := Set.mem_iUnion₂.mpr ⟨Q₀, hQ₀mem, hp⟩
      rw [← hQs_eq] at hpIn
      exact hpIn.2
    -- Align `u0` and `w₀` so `Q_blk` is a pure block `(a₀, b₀)` of a strip `Xstar = X.strip wstar`!
    have hAlign : ∃ wstar : List Bool, u0 <+: wstar ∧ w₀ <+: wstar := by
      rcases hQ₀all [] with ⟨p, hpX, _, hpQ₀⟩
      rw [Sec.strip_nil, secSet_strip] at hpX
      rcases hpX with ⟨s₁, hs₁u, t₁, _, hpEq1⟩
      rw [hQ₀eq, secSet_box] at hpQ₀
      rcases hpQ₀ with ⟨s₂, hs₂w, t₂, _, hpEq2⟩
      have hseq : s₁ = s₂ := (secPt_injective X (hpEq1.symm.trans hpEq2)).1
      subst hseq
      rcases cyl_dichotomy u0 w₀ with hdisj | hsub | hsub
      · exact (Set.disjoint_left.mp hdisj hs₁u hs₂w).elim
      · exact ⟨u0, List.prefix_refl _, cyl_subset_iff_prefix.mp hsub⟩
      · exact ⟨w₀, cyl_subset_iff_prefix.mp hsub, List.prefix_refl _⟩
    rcases hAlign with ⟨wstar, hu0_pre, hw₀_pre⟩
    let Xstar : Sec := X.strip wstar
    let Qblk : Sec := X.box wstar a₀ b₀ ha₀ hab₀ hb₀
    have hQblk_subQ₀ : secSet Qblk ⊆ secSet Q₀ := by
      intro p hp
      rw [hQ₀eq, secSet_box]
      rw [secSet_box] at hp
      rcases hp with ⟨s, hs, t, ht, rfl⟩
      exact ⟨s, (cyl_subset_iff_prefix.mpr hw₀_pre) hs, t, ht, rfl⟩
    -- Every strip of `Qblk` meets `S`!
    have hQblk_allS : ∀ v : List Bool, (secSet (Qblk.strip v) ∩ S).Nonempty := by
      intro v
      let wv := stripConcatWord wstar v
      have hu0_wv : u0 <+: wv := hu0_pre.trans ⟨_, rfl⟩
      rcases exists_stripConcatWord_of_prefix hu0_wv with ⟨v', hv'⟩
      have hne := hQ₀all v'
      rw [Sec.strip_strip_eq, hv'] at hne
      rcases hne with ⟨p, hpXv, hpS, hpQ₀⟩
      refine ⟨p, ?_, hpS⟩
      rw [secSet_strip] at hpXv
      rcases hpXv with ⟨s₁, hs₁, t₁, _, hpEq1⟩
      rw [hQ₀eq, secSet_box] at hpQ₀
      rcases hpQ₀ with ⟨s₂, _, t₂, ht₂, hpEq2⟩
      rcases secPt_injective X (hpEq1.symm.trans hpEq2) with ⟨rfl, rfl⟩
      change p ∈ secSet ((X.block a₀ b₀ ha₀ hab₀ hb₀).strip wstar |>.strip v)
      rw [Sec.strip_strip_eq, secSet_strip]
      exact ⟨s₁, hs₁, t₁, ht₂, hpEq1⟩
    -- Extract the good open separation `(D, E)` of `S`!
    rcases hSgood with ⟨hScl, D, E, hD, hE, _, _, hDE, hScov, hSgood_hit⟩
    -- Pick `pD ∈ secSet Qblk ∩ D`, and build open box `L = Cyl wL × (aL, bL)` with `secClosure L ⊆ D ∩ secSet Qblk`!
    have hQblk_hitS : (secSet Qblk ∩ S).Nonempty := by simpa using hQblk_allS []
    rcases (hSgood_hit Qblk hQblk_hitS).1 with ⟨pD, hpD_Q, hpD_D⟩
    -- Express `pD` in `X`-coordinates!
    have hpD_X : pD ∈ secSet X := by
      rw [secSet_box] at hpD_Q; rcases hpD_Q with ⟨s, _, t, ht, rfl⟩
      exact ⟨s, t, ⟨lt_of_le_of_lt (by exact_mod_cast ha₀) ht.1,
        lt_of_lt_of_le ht.2 (by exact_mod_cast hb₀)⟩, rfl⟩
    rcases exists_box_in_open (hD.inter (isOpen_secSet Qblk)) hpD_X ⟨hpD_D, hpD_Q⟩ with
      ⟨wL0, aL0, bL0, haL0, habL0, hbL0, hpD_L0, hL0_sub⟩
    -- Intersect `wL0` with `wstar` using `pD`'s strand `sD`!
    rw [secSet_box] at hpD_Q hpD_L0
    rcases hpD_Q with ⟨sD, hsD_star, tD, htD_0, hpD_eq1⟩
    rcases hpD_L0 with ⟨sD', hsD'_L0, tD', htD'_L0, hpD_eq2⟩
    rcases secPt_injective X (hpD_eq1.symm.trans hpD_eq2) with ⟨rfl, rfl⟩
    let mL := max wstar.length wL0.length
    let wL := prefixOf sD mL
    have hwstar_pre_wL : wstar <+: wL := by
      rw [← mem_cyl_iff_prefixOf.mp hsD_star]
      exact prefixOf_isPrefix_of_le sD (le_max_left _ _)
    have hwL0_pre_wL : wL0 <+: wL := by
      rw [← mem_cyl_iff_prefixOf.mp hsD'_L0]
      exact prefixOf_isPrefix_of_le sD (le_max_right _ _)
    -- Pick a rational `qD ∈ (max a₀ aL0, min b₀ bL0)`: then `Cyl wL × {qD} ⊆ D`!
    obtain ⟨qD, hqD_lo, hqD_hi⟩ := exists_rat_btwn
      (show max (a₀ : ℝ) (aL0 : ℝ) < min (b₀ : ℝ) (bL0 : ℝ) by
        exact max_lt (lt_min htD_0.2 htD'_L0.2 |> lt_trans htD_0.1)
          (lt_min htD_0.2 htD'_L0.2 |> lt_trans htD'_L0.1))
    have hqD_gt_a₀ : a₀ < qD := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hqD_lo)
    have hqD_lt_b₀ : qD < b₀ := by exact_mod_cast (lt_of_lt_of_le hqD_hi (min_le_left _ _))
    have hqD_inD : ∀ s ∈ Cyl wL,
        secPt X s (qD : ℝ) ⟨by exact_mod_cast (ha₀.trans hqD_gt_a₀.le),
          by exact_mod_cast (hqD_lt_b₀.le.trans hb₀)⟩ ∈ D := by
      intro s hs
      have hcl : secPt X s (qD : ℝ) ⟨by exact_mod_cast (ha₀.trans hqD_gt_a₀.le),
          by exact_mod_cast (hqD_lt_b₀.le.trans hb₀)⟩ ∈ secClosure (X.box wL0 aL0 bL0 haL0 habL0 hbL0) := by
        rw [secClosure_box]
        refine ⟨s, (cyl_subset_iff_prefix.mpr hwL0_pre_wL) hs, (qD : ℝ),
          ⟨(lt_of_le_of_lt (le_max_right _ _) hqD_lo).le,
           (lt_of_lt_of_le hqD_hi (min_le_right _ _)).le⟩, rfl⟩
      exact (hL0_sub hcl).1.1
    -- Now on strip `Y_L := Qblk.strip vL` (corresponding to `wL`), `Y_L` meets `S`, hence meets `E`!
    rcases exists_stripConcatWord_of_prefix hwstar_pre_wL with ⟨vL, hvL⟩
    have hYL_hitS : (secSet (Qblk.strip vL) ∩ S).Nonempty := hQblk_allS vL
    rcases (hSgood_hit (Qblk.strip vL) hYL_hitS).2 with ⟨pE, hpE_YL, hpE_E⟩
    have hYL_eq : Qblk.strip vL = X.box wL a₀ b₀ ha₀ hab₀ hb₀ := by
      unfold Qblk Sec.box; rw [Sec.strip_strip_eq, hvL]
    rw [hYL_eq, secSet_box] at hpE_YL
    rcases hpE_YL with ⟨sE, hsE_wL, tE, htE_0, hpE_eq⟩
    -- Shrink an open product nbhd around `(sE, tE)` inside `E` to get `wZ` (`wL <+: wZ`) and rational `qE ≠ qD`!
    have hEpre : IsOpen ((fun x : CantorSeq × Set.Icc (X.a : ℝ) (X.b : ℝ) => secPt X x.1 x.2.1 x.2.2) ⁻¹' E) :=
      hE.preimage (continuous_secPt X)
    have hEmem : (sE, ⟨tE, ⟨le_trans (by exact_mod_cast ha₀) htE_0.1.le,
        le_trans htE_0.2.le (by exact_mod_cast hb₀)⟩⟩) ∈
        (fun x : CantorSeq × Set.Icc (X.a : ℝ) (X.b : ℝ) => secPt X x.1 x.2.1 x.2.2) ⁻¹' E := by
      show secPt X sE tE _ ∈ E; rwa [← hpE_eq]
    rw [isOpen_prod_iff] at hEpre
    rcases hEpre sE _ hEmem with ⟨U₁, U₂, hU₁, hU₂, hsE_U₁, htE_U₂, hEprod⟩
    rcases exists_cyl_subset_of_isOpen hU₁ hsE_U₁ with ⟨mE, hmE⟩
    rcases Metric.isOpen_iff.mp hU₂ _ htE_U₂ with ⟨rE, hrE, hballE⟩
    have htE_ne_qD : tE ≠ (qD : ℝ) := by
      intro heq
      subst heq
      have h1 : pE ∈ D := by rw [hpE_eq]; exact hqD_inD sE hsE_wL
      exact Set.disjoint_left.mp hDE h1 hpE_E
    -- Pick rational `qE ∈ (a₀, b₀)` within `rE / 2` of `tE` and `≠ qD`!
    have hex_qE : ∃ (qE : ℚ) (hgt : a₀ < qE) (hlt : qE < b₀), qE ≠ qD ∧
        (⟨(qE : ℝ), ⟨by exact_mod_cast (ha₀.trans hgt.le),
          by exact_mod_cast (hlt.le.trans hb₀)⟩⟩ : Set.Icc (X.a : ℝ) (X.b : ℝ)) ∈ U₂ := by
      let δE := min (rE / 2) (|tE - (qD : ℝ)| / 2)
      have hδE : 0 < δE := lt_min (half_pos hrE) (half_pos (abs_pos.mpr (sub_ne_zero.mpr htE_ne_qD)))
      obtain ⟨qE, hqE1, hqE2⟩ := exists_rat_btwn
        (show max (a₀ : ℝ) (tE - δE) < min (b₀ : ℝ) (tE + δE) by
          exact max_lt (lt_min (by linarith [htE_0.1, htE_0.2]) (by linarith [htE_0.1, hδE]))
            (lt_min (by linarith [htE_0.2, hδE]) (by linarith [hδE])))
      have hqE_gt : a₀ < qE := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hqE1)
      have hqE_lt : qE < b₀ := by exact_mod_cast (lt_of_lt_of_le hqE2 (min_le_left _ _))
      have hqE_ne : qE ≠ qD := by
        intro heq; subst heq
        have h1 : tE - δE < (qE : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqE1
        have h2 : (qE : ℝ) < tE + δE := lt_of_lt_of_le hqE2 (min_le_right _ _)
        have habs : |tE - (qE : ℝ)| < δE := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith [min_le_right (rE / 2) (|tE - (qE : ℝ)| / 2)]
      refine ⟨qE, hqE_gt, hqE_lt, hqE_ne, ?_⟩
      apply hballE; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
      have h1 : tE - δE < (qE : ℝ) := lt_of_le_of_lt (le_max_right _ _) hqE1
      have h2 : (qE : ℝ) < tE + δE := lt_of_lt_of_le hqE2 (min_le_right _ _)
      have hle : δE ≤ rE / 2 := min_le_left _ _
      constructor <;> linarith
    rcases hex_qE with ⟨qE, hqE_gt, hqE_lt, hqE_ne, hqE_U₂⟩
    let mZ := max wL.length mE
    let wZ := prefixOf sE mZ
    have hwL_pre_wZ : wL <+: wZ := by
      rw [← mem_cyl_iff_prefixOf.mp hsE_wL]
      exact prefixOf_isPrefix_of_le sE (le_max_left _ _)
    have hwZ_mE : Cyl wZ ⊆ Cyl (prefixOf sE mE) :=
      cyl_subset_iff_prefix.mpr (prefixOf_isPrefix_of_le sE (le_max_right _ _))
    have hqD_wZ : ∀ s ∈ Cyl wZ,
        secPt X s (qD : ℝ) ⟨by exact_mod_cast (ha₀.trans hqD_gt_a₀.le),
          by exact_mod_cast (hqD_lt_b₀.le.trans hb₀)⟩ ∈ D :=
      fun s hs => hqD_inD s ((cyl_subset_iff_prefix.mpr hwL_pre_wZ) hs)
    have hqE_wZ : ∀ s ∈ Cyl wZ,
        secPt X s (qE : ℝ) ⟨by exact_mod_cast (ha₀.trans hqE_gt.le),
          by exact_mod_cast (hqE_lt.le.trans hb₀)⟩ ∈ E :=
      fun s hs => hEprod (Set.mk_mem_prod (hmE (hwZ_mE hs)) hqE_U₂)
    -- Build the block `Q = X.box wZ q_lo q_hi` of the strip `Z_W := X.strip wZ`!
    let qLo := min qD qE
    let qHi := max qD qE
    have hqLo_ge : X.a ≤ qLo := ha₀.trans (le_min hqD_gt_a₀.le hqE_gt.le)
    have hqLo_lt : qLo < qHi := min_lt_max.mpr hqE_ne.symm
    have hqHi_le : qHi ≤ X.b := (max_le hqD_lt_b₀.le hqE_lt.le).trans hb₀
    let Q : Sec := X.box wZ qLo qHi hqLo_ge hqLo_lt hqHi_le
    let Z_W : Sec := X.strip wZ
    -- Verify `Q` is a block of `Z_W`, `secSet Q ⊆ secSet U`, and `InG S Q`!
    have hQ_subU : secSet Q ⊆ secSet U := by
      refine Set.Subset.trans ?_ (hQblk_subQ₀.trans hQ₀subU)
      intro p hp; rw [secSet_box] at hp ⊢
      rcases hp with ⟨s, hs, t, ht, rfl⟩
      have h1 : (a₀ : ℝ) < t := lt_of_le_of_lt (by exact_mod_cast (le_min hqD_gt_a₀.le hqE_gt.le)) ht.1
      have h2 : t < (b₀ : ℝ) := lt_of_lt_of_le ht.2 (by exact_mod_cast (max_le hqD_lt_b₀.le hqE_lt.le))
      exact ⟨s, (cyl_subset_iff_prefix.mpr (hwstar_pre_wL.trans hwL_pre_wZ)) hs, t, ⟨h1, h2⟩, rfl⟩
    -- Show `InG S Q` directly from `hqD_wZ`, `hqE_wZ`, and `Sᶜ = D ∪ E`!
    have hQ_inG : InG S Q := by
      have hbuild (A₀ B₀ : Set BH) (hA₀ : IsOpen A₀) (hB₀ : IsOpen B₀) (hAB₀ : Disjoint A₀ B₀)
          (hcov₀ : Sᶜ = A₀ ∪ B₀)
          (hEndA : ∀ s ∈ Cyl wZ, secPt (X.block qLo qHi hqLo_ge hqLo_lt hqHi_le) s qLo
            ⟨le_rfl, by exact_mod_cast hqLo_lt.le⟩ ∈ A₀)
          (hEndB : ∀ s ∈ Cyl wZ, secPt (X.block qLo qHi hqLo_ge hqLo_lt hqHi_le) s qHi
            ⟨by exact_mod_cast hqLo_lt.le, le_rfl⟩ ∈ B₀) :
          InG S Q := by
        let QB := X.block qLo qHi hqLo_ge hqLo_lt hqHi_le
        have hQeq_strip : Q = QB.strip wZ := rfl
        have hdisjEnds : Disjoint S (secEnds Q) := by
          rw [Set.disjoint_left]; intro q hqS hqE
          rw [hQeq_strip] at hqE
          have hqAB : q ∈ A₀ ∪ B₀ := by
            rcases secEnds_strip_cases QB wZ with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
            · rcases hqE with h0 | h1
              · rw [hE0] at h0; rcases h0 with ⟨s, hs, rfl⟩; exact Or.inl (hEndA s hs)
              · rw [hE1] at h1; rcases h1 with ⟨s, hs, rfl⟩; exact Or.inr (hEndB s hs)
            · rcases hqE with h0 | h1
              · rw [hE0] at h0; rcases h0 with ⟨s, hs, rfl⟩; exact Or.inr (hEndB s hs)
              · rw [hE1] at h1; rcases h1 with ⟨s, hs, rfl⟩; exact Or.inl (hEndA s hs)
          rw [← hcov₀] at hqAB; exact hqAB hqS
        have hcovQ : secSet Q \ S = (secSet Q ∩ A₀) ∪ (secSet Q ∩ B₀) := by
          ext q; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_inter_iff]
          have : q ∉ S ↔ q ∈ A₀ ∨ q ∈ B₀ := by rw [← Set.mem_compl_iff, hcov₀, Set.mem_union]
          rw [this]; tauto
        have hcl_open (O : Set BH) (hO : IsOpen O) (q : BH) (hqO : q ∈ O) (hqCl : q ∈ closure (secSet Q)) :
            q ∈ closure (secSet Q ∩ O) := by
          rw [mem_closure_iff]; intro V' hV' hqV'
          rcases mem_closure_iff.mp hqCl (V' ∩ O) (hV'.inter hO) ⟨hqV', hqO⟩ with ⟨z, ⟨hzV', hzO⟩, hzQ⟩
          exact ⟨z, hzV', hzQ, hzO⟩
        rcases secEnds_strip_cases QB wZ with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
        · refine ⟨hdisjEnds, secSet Q ∩ A₀, secSet Q ∩ B₀,
            (isOpen_secSet Q).inter hA₀, (isOpen_secSet Q).inter hB₀,
            hAB₀.mono Set.inter_subset_right Set.inter_subset_right, hcovQ, ?_, ?_⟩
          · intro q hq0; rw [hQeq_strip, hE0] at hq0; rcases hq0 with ⟨s, hs, rfl⟩
            exact hcl_open A₀ hA₀ _ (hEndA s hs)
              (by rw [closure_secSet]; exact secEnds_subset_secClosure Q (Or.inl (by rw [hQeq_strip, hE0]; exact ⟨s, hs, rfl⟩)))
          · intro q hq1; rw [hQeq_strip, hE1] at hq1; rcases hq1 with ⟨s, hs, rfl⟩
            exact hcl_open B₀ hB₀ _ (hEndB s hs)
              (by rw [closure_secSet]; exact secEnds_subset_secClosure Q (Or.inr (by rw [hQeq_strip, hE1]; exact ⟨s, hs, rfl⟩)))
        · refine ⟨hdisjEnds, secSet Q ∩ B₀, secSet Q ∩ A₀,
            (isOpen_secSet Q).inter hB₀, (isOpen_secSet Q).inter hA₀,
            hAB₀.symm.mono Set.inter_subset_right Set.inter_subset_right,
            by rw [Set.union_comm]; exact hcovQ, ?_, ?_⟩
          · intro q hq0; rw [hQeq_strip, hE0] at hq0; rcases hq0 with ⟨s, hs, rfl⟩
            exact hcl_open B₀ hB₀ _ (hEndB s hs)
              (by rw [closure_secSet]; exact secEnds_subset_secClosure Q (Or.inl (by rw [hQeq_strip, hE0]; exact ⟨s, hs, rfl⟩)))
          · intro q hq1; rw [hQeq_strip, hE1] at hq1; rcases hq1 with ⟨s, hs, rfl⟩
            exact hcl_open A₀ hA₀ _ (hEndA s hs)
              (by rw [closure_secSet]; exact secEnds_subset_secClosure Q (Or.inr (by rw [hQeq_strip, hE1]; exact ⟨s, hs, rfl⟩)))
      rcases lt_or_gt_of_ne hqE_ne.symm with hlt | hgt
      · have hlo : qLo = qD := min_eq_left hlt.le
        have hhi : qHi = qE := max_eq_right hlt.le
        refine hbuild D E hD hE hDE hScov (fun s hs => ?_) (fun s hs => ?_)
        · simpa [secPt, Sec.block, hlo] using hqD_wZ s hs
        · simpa [secPt, Sec.block, hhi] using hqE_wZ s hs
      · have hlo : qLo = qE := min_eq_right hgt.le
        have hhi : qHi = qD := max_eq_left hgt.le
        refine hbuild E D hE hD hDE.symm (by rw [Set.union_comm]; exact hScov)
          (fun s hs => ?_) (fun s hs => ?_)
        · simpa [secPt, Sec.block, hlo] using hqE_wZ s hs
        · simpa [secPt, Sec.block, hhi] using hqD_wZ s hs
    -- Relate `Q` as a block of `Z_W = X.strip wZ`!
    have hQ_block_ZW : ∃ (aZ bZ : ℚ) (haZ : Z_W.a ≤ aZ) (habZ : aZ < bZ) (hbZ : bZ ≤ Z_W.b),
        Q = Z_W.block aZ bZ haZ habZ hbZ := by
      have hQa : Z_W.a ≤ Q.a := by
        have h1 : ((Z_W.a : ℚ) : ℝ) ≤ (Q.a : ℝ) := by
          have hsub : iterAngle wZ '' Set.Icc (qLo : ℝ) (qHi : ℝ) ⊆
              iterAngle wZ '' Set.Icc (X.a : ℝ) (X.b : ℝ) :=
            Set.image_mono fun t ht => ⟨le_trans (by exact_mod_cast hqLo_ge) ht.1,
              le_trans ht.2 (by exact_mod_cast hqHi_le)⟩
          rw [iterAngle_image_Icc_shrinkBounds wZ hqLo_lt.le,
              iterAngle_image_Icc_shrinkBounds wZ X.hab.le] at hsub
          exact (hsub ⟨le_rfl, by exact_mod_cast Q.hab.le⟩).1
        exact_mod_cast h1
      have hQb : Q.b ≤ Z_W.b := by
        have h1 : (Q.b : ℝ) ≤ ((Z_W.b : ℚ) : ℝ) := by
          have hsub : iterAngle wZ '' Set.Icc (qLo : ℝ) (qHi : ℝ) ⊆
              iterAngle wZ '' Set.Icc (X.a : ℝ) (X.b : ℝ) :=
            Set.image_mono fun t ht => ⟨le_trans (by exact_mod_cast hqLo_ge) ht.1,
              le_trans ht.2 (by exact_mod_cast hqHi_le)⟩
          rw [iterAngle_image_Icc_shrinkBounds wZ hqLo_lt.le,
              iterAngle_image_Icc_shrinkBounds wZ X.hab.le] at hsub
          exact (hsub ⟨by exact_mod_cast Q.hab.le, le_rfl⟩).2
        exact_mod_cast h1
      refine ⟨Q.a, Q.b, hQa, Q.hab, hQb, ?_⟩
      exact Sec.ext_fields rfl rfl rfl
    rcases hQ_block_ZW with ⟨aZ, bZ, haZ, habZ, hbZ, hQeq⟩
    have hSQ_sep : IsSeparating (S ∩ secSet Q) := (isSeparating_inter_secSet hScl hQ_inG).1
    have hZW_inG : InG (S ∩ secSet Q) Z_W := by
      have hQ_inG' : InG S (Z_W.block aZ bZ haZ habZ hbZ) := hQeq ▸ hQ_inG
      have h := inG_inter_block_super haZ habZ hbZ hScl hQ_inG'
      rwa [← hQeq] at h
    have hZW_eq : Z_W = W.strip (stripConcatWord wX wZ) := by
      unfold Z_W X; exact Sec.strip_strip_eq W wX wZ
    rw [hZW_eq] at hZW_inG
    -- Apply `hfail` to `(stripConcatWord wX wZ, S ∩ secSet Q)`!
    rcases hfail (stripConcatWord wX wZ) (S ∩ secSet Q) hSQ_sep
        (hSA.mono_left Set.inter_subset_left) hZW_inG with ⟨J, hJinG, hJdisjB⟩
    -- Apply `exists_inG_subset_inter` to get `V ∈ G(S)` with `secSet V ⊆ secSet J ∩ secSet Q`!
    rcases exists_inG_subset_inter hScl hQ_inG hJinG with ⟨V, hVsub, hVinG⟩
    refine ⟨V, hVsub.trans (Set.inter_subset_right.trans hQ_subU), hVinG, ?_⟩
    rw [Set.disjoint_left]
    rintro p ⟨_, hpV⟩ ⟨_, hpClB⟩
    have hpJ : p ∈ secSet J := (hVsub hpV).1
    have hdisjCl : Disjoint (secSet J) (closure B) := hJdisjB.closure_right (isOpen_secSet J)
    exact Set.disjoint_left.mp hdisjCl hpJ hpClB

/-! ### 3. Transfinite Recursion State and Construction under CH -/

/-- State carried across countable ordinals `α < ω₁`. -/
structure StageState where
  A : Set BH
  Z : Set BH
  K : Set (Set BH)

/-- Invariant H1–H5 (plus `composant originBH ⊆ Z`) preserved at every stage `α < ω₁`. -/
def StageInv (st : StageState) : Prop :=
  Disjoint st.A st.Z ∧
  (∀ p ∈ st.A, composant p \ {p} ⊆ st.Z) ∧
  st.A.Countable ∧
  st.K.Countable ∧
  st.Z ⊆ ⋃ K ∈ st.K, K ∧
  (∀ S : Set BH, IsGoodSeparating S → ∀ K ∈ st.K,
    (S ∩ st.A).Nonempty ∨ (∃ q : BH, K = composant q) ∨ IsGAvoidable S K) ∧
  composant originBH ⊆ st.Z

/-- Initial state at ordinal `0`. -/
noncomputable def stageInit : StageState :=
  ⟨∅, composant originBH, {composant originBH}⟩

lemma stageInit_inv : StageInv stageInit := by
  refine ⟨Set.empty_disjoint _, (fun _ h => nomatch h), Set.countable_empty,
    Set.countable_singleton _, ?_, ?_, Set.Subset.rfl⟩
  · intro x hx; exact Set.mem_iUnion₂.mpr ⟨composant originBH, Set.mem_singleton _, hx⟩
  · intro _ _ K hK
    simp only [stageInit, Set.mem_singleton_iff] at hK
    exact Or.inr (Or.inl ⟨originBH, hK⟩)

/-- Existence of a valid successor stage for Case 1 (`Sum.inr S`) or Case 2 (`Sum.inl B₀`). -/
lemma exists_stage_succ (item : GoodB ⊕ GoodS) (st : StageState) (hst : StageInv st) :
    ∃ st' : StageState,
      StageInv st' ∧
      st.A ⊆ st'.A ∧ st.Z ⊆ st'.Z ∧ st.K ⊆ st'.K ∧
      (∀ S : GoodS, item = Sum.inr S → (st'.A ∩ S.1).Nonempty) ∧
      (∀ B₀ : GoodB, item = Sum.inl B₀ →
        (B₀.1 \ st.Z).Nonempty →
        (∃ T : Set BH, IsSeparating T ∧ T \ (B₀.1 \ st.Z) ⊆ st'.Z) ∨
        (∃ W : Sec, (secSet W ∩ (B₀.1 \ st.Z)).Nonempty ∧
          (secSet W ∩ closure (B₀.1 \ st.Z)) \ st.A ⊆ st'.Z)) := by
  rcases hst with ⟨hAZ, hComp, hAcount, hKcount, hZK, hH5, hOrig⟩
  cases item with
  | inr S =>
    -- Case 1: Pick `p ∈ S.1 \ st.Z`!
    have hex_p : ∃ p ∈ S.1, p ∉ st.Z := by
      by_cases hhit : (S.1 ∩ st.A).Nonempty
      · rcases hhit with ⟨p, hpS, hpA⟩
        exact ⟨p, hpS, fun hpZ => Set.disjoint_left.mp hAZ hpA hpZ⟩
      · have hKcond : ∀ K ∈ st.K, (∃ q : BH, K = composant q) ∨ IsGAvoidable S.1 K := by
          intro K hK
          rcases hH5 S.1 S.2 K hK with h1 | h2 | h3
          · exact (hhit h1).elim
          · exact Or.inl h2
          · exact Or.inr h3
        rcases rudin_lemma_1 S.2.isSeparating hKcount hKcond with ⟨p, hpS, hpNotK⟩
        refine ⟨p, hpS, fun hpZ => ?_⟩
        rcases Set.mem_iUnion₂.mp (hZK hpZ) with ⟨K, hK, hpK⟩
        exact hpNotK K hK hpK
    rcases hex_p with ⟨p, hpS, hpNotZ⟩
    let st' : StageState :=
      ⟨st.A ∪ {p}, st.Z ∪ (composant p \ {p}), st.K ∪ {composant p}⟩
    refine ⟨st', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Set.subset_union_left, Set.subset_union_left,
      Set.subset_union_left, ?_, fun _ h => by cases h⟩
    · rw [Set.disjoint_left]
      rintro x (hxA | rfl) (hxZ | ⟨hxC, hxne⟩)
      · exact Set.disjoint_left.mp hAZ hxA hxZ
      · have hpC : p ∈ composant x \ {x} := ⟨composant_symm hxC, fun heq => hxne heq.symm⟩
        exact hpNotZ (hComp x hxA hpC)
      · exact hpNotZ hxZ
      · exact hxne rfl
    · rintro q (hqA | rfl) x hx
      · exact Or.inl (hComp q hqA hx)
      · exact Or.inr hx
    · exact hAcount.union (Set.countable_singleton p)
    · exact hKcount.union (Set.countable_singleton _)
    · rintro x (hxZ | ⟨hxC, _⟩)
      · rcases Set.mem_iUnion₂.mp (hZK hxZ) with ⟨K, hK, hxK⟩
        exact Set.mem_iUnion₂.mpr ⟨K, Or.inl hK, hxK⟩
      · exact Set.mem_iUnion₂.mpr ⟨composant p, Or.inr rfl, hxC⟩
    · intro S' hS' K hK
      rcases hK with hK | rfl
      · rcases hH5 S' hS' K hK with h1 | h2 | h3
        · exact Or.inl (h1.mono (Set.inter_subset_inter_right S' Set.subset_union_left))
        · exact Or.inr (Or.inl h2)
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl ⟨p, rfl⟩)
    · exact hOrig.trans Set.subset_union_left
    · intro S' hEq; injection hEq with hEq; subst hEq
      exact ⟨p, Or.inr rfl, hpS⟩
  | inl B₀ =>
    -- Case 2: Let `B := B₀.1 \ st.Z` and `A := st.A \ B₀.1`!
    let B : Set BH := B₀.1 \ st.Z
    let A : Set BH := st.A \ B₀.1
    have hA_count : A.Countable := hAcount.mono Set.sdiff_subset
    have hB_count : B.Countable := B₀.2.1.mono Set.sdiff_subset
    have hnoComp : ∀ a ∈ A, ∀ b ∈ B, b ∉ composant a := by
      intro a ⟨haA, haNotB₀⟩ b ⟨hbB₀, hbNotZ⟩ hba
      have hne : b ≠ a := fun h => haNotB₀ (h ▸ hbB₀)
      exact hbNotZ (hComp a haA ⟨hba, hne⟩)
    have h0B : originBH ∉ B := fun h => h.2 (hOrig (mem_composant_self originBH))
    by_cases hCase2i : B.Nonempty ∧
        ∀ W : Sec, (secSet W ∩ B).Nonempty → ∃ w : List Bool, LambdaProp A B (W.strip w)
    · -- Case 2(i): Apply Rudin Lemma 3!
      rcases rudin_lemma_3 hA_count hB_count hnoComp h0B hCase2i.1 hCase2i.2 with
        ⟨T, hTsep, hTdisjA, hTavoid⟩
      let st' : StageState :=
        ⟨st.A ∪ B,
         st.Z ∪ (⋃ p ∈ B, composant p \ {p}) ∪ (T \ B),
         st.K ∪ (⋃ p ∈ B, {composant p}) ∪ {T}⟩
      refine ⟨st', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, Set.subset_union_left,
        Set.subset_union_left.trans Set.subset_union_left,
        Set.subset_union_left.trans Set.subset_union_left,
        (fun _ h => nomatch h), ?_⟩
      · -- H1: `Disjoint st'.A st'.Z`
        rw [Set.disjoint_left]
        rintro x (hxA | hxB) ((hxZ | hxComp) | ⟨hxT, hxNotB⟩)
        · exact Set.disjoint_left.mp hAZ hxA hxZ
        · rcases Set.mem_iUnion₂.mp hxComp with ⟨p, hpB, hxp, hxne⟩
          exact hpB.2 (hComp x hxA ⟨composant_symm hxp, fun h => hxne h.symm⟩)
        · have hxNotB₀ : x ∉ B₀.1 := fun hxB₀ =>
            hxNotB ⟨hxB₀, fun hxZ => Set.disjoint_left.mp hAZ hxA hxZ⟩
          exact Set.disjoint_left.mp hTdisjA hxT ⟨hxA, hxNotB₀⟩
        · exact hxB.2 hxZ
        · rcases Set.mem_iUnion₂.mp hxComp with ⟨p, hpB, hxp, hxne⟩
          exact hxne (B₀.2.2 p hpB.1 x hxB.1 hxp)
        · exact hxNotB hxB
      · -- H2
        rintro q (hqA | hqB) x hx
        · exact Or.inl (Or.inl (hComp q hqA hx))
        · exact Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨q, hqB, hx⟩))
      · exact hAcount.union hB_count
      · exact (hKcount.union (hB_count.biUnion fun _ _ => Set.countable_singleton _)).union
          (Set.countable_singleton _)
      · rintro x ((hxZ | hxComp) | ⟨hxT, _⟩)
        · rcases Set.mem_iUnion₂.mp (hZK hxZ) with ⟨K, hK, hxK⟩
          exact Set.mem_iUnion₂.mpr ⟨K, Or.inl (Or.inl hK), hxK⟩
        · rcases Set.mem_iUnion₂.mp hxComp with ⟨p, hpB, hxp, _⟩
          exact Set.mem_iUnion₂.mpr ⟨composant p,
            Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p, hpB, Set.mem_singleton _⟩)), hxp⟩
        · exact Set.mem_iUnion₂.mpr ⟨T, Or.inr rfl, hxT⟩
      · intro S' hS' K hK
        rcases hK with (hK | hKC) | rfl
        · rcases hH5 S' hS' K hK with h1 | h2 | h3
          · exact Or.inl (h1.mono (Set.inter_subset_inter_right S' Set.subset_union_left))
          · exact Or.inr (Or.inl h2)
          · exact Or.inr (Or.inr h3)
        · rcases Set.mem_iUnion₂.mp hKC with ⟨p, _, rfl⟩
          exact Or.inr (Or.inl ⟨p, rfl⟩)
        · by_cases hhit : (S' ∩ (st.A ∪ B)).Nonempty
          · exact Or.inl hhit
          · have hS'disjB : Disjoint S' B := by
              rw [Set.disjoint_left]; intro x hxS hxB; exact hhit ⟨x, hxS, Or.inr hxB⟩
            exact Or.inr (Or.inr (hTavoid S' hS'.isSeparating hS'disjB))
      · exact hOrig.trans (Set.subset_union_left.trans Set.subset_union_left)
      · intro B₁ hEq _; injection hEq with hEq; subst hEq
        exact Or.inl ⟨T, hTsep, Set.subset_union_right⟩
    · -- Case 2(ii): either `B = ∅` or `∃ W` witnessing failure of `h2`!
      by_cases hBne : B.Nonempty
      · -- Case 2(ii)(b)
        have hexW : ∃ W : Sec, (secSet W ∩ B).Nonempty ∧
            ∀ w : List Bool, ¬ LambdaProp A B (W.strip w) := by
          by_contra hall; push Not at hall
          exact hCase2i ⟨hBne, hall⟩
        rcases hexW with ⟨W, hWB, hWfail⟩
        have hfail' : ∀ (w : List Bool) (S' : Set BH), IsSeparating S' → Disjoint S' A →
            InG S' (W.strip w) → ∃ J : Sec, InG S' J ∧ Disjoint (secSet J) B := by
          intro w S' hS' hS'A hInG
          by_contra hno; push Not at hno
          apply hWfail w
          refine ⟨S', hS', hS'A, hInG, fun J hJ => ?_⟩
          have := hno J hJ
          rwa [Set.not_disjoint_iff_nonempty_inter] at this
        let Knew : Set BH := secSet W ∩ closure B
        let st' : StageState := ⟨st.A, st.Z ∪ (Knew \ st.A), st.K ∪ {Knew}⟩
        refine ⟨st', ⟨?_, ?_, hAcount, hKcount.union (Set.countable_singleton _), ?_, ?_,
          hOrig.trans Set.subset_union_left⟩,
          Set.Subset.rfl, Set.subset_union_left, Set.subset_union_left,
          (fun _ h => nomatch h), ?_⟩
        · rw [Set.disjoint_left]
          rintro x hxA (hxZ | ⟨_, hxNotA⟩)
          · exact Set.disjoint_left.mp hAZ hxA hxZ
          · exact hxNotA hxA
        · intro p hp x hx; exact Or.inl (hComp p hp hx)
        · rintro x (hxZ | ⟨hxK, _⟩)
          · rcases Set.mem_iUnion₂.mp (hZK hxZ) with ⟨K, hK, hxK⟩
            exact Set.mem_iUnion₂.mpr ⟨K, Or.inl hK, hxK⟩
          · exact Set.mem_iUnion₂.mpr ⟨Knew, Or.inr rfl, hxK⟩
        · intro S' hS' K hK
          rcases hK with hK | rfl
          · exact hH5 S' hS' K hK
          · by_cases hhit : (S' ∩ st.A).Nonempty
            · exact Or.inl hhit
            · have hS'disjA : Disjoint S' A := by
                rw [Set.disjoint_left]; intro x hxS hxA; exact hhit ⟨x, hxS, hxA.1⟩
              exact Or.inr (Or.inr (case2iib_isGAvoidable W hfail' hS' hS'disjA))
        · intro B₁ hEq _; injection hEq with hEq; subst hEq
          exact Or.inr ⟨W, hWB, Set.subset_union_right⟩
      · -- Case 2(ii)(a): `B = ∅`, keep state unchanged!
        refine ⟨st, ⟨hAZ, hComp, hAcount, hKcount, hZK, hH5, hOrig⟩,
          Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl, (fun _ h => nomatch h), ?_⟩
        intro B₁ hEq hne; injection hEq with hEq; subst hEq; exact (hBne hne).elim

/-- Chosen successor step on unconstrained `StageState`. -/
noncomputable def stepSucc (enum : Ordinal.{0} → GoodB ⊕ GoodS) (α : Ordinal.{0})
    (st : StageState) : StageState :=
  open Classical in
  if h : StageInv st then Classical.choose (exists_stage_succ (enum α) st h) else st

/-- Transfinite sequence of states defined for all ordinals via `Ordinal.limitRecOn`. -/
noncomputable def buildState (enum : Ordinal.{0} → GoodB ⊕ GoodS) : Ordinal.{0} → StageState :=
  fun α => Ordinal.limitRecOn α
    stageInit
    (fun β prev => stepSucc enum β prev)
    (fun β _ f => ⟨⋃ γ : Set.Iio β, (f γ.1 γ.2).A,
                   ⋃ γ : Set.Iio β, (f γ.1 γ.2).Z,
                   ⋃ γ : Set.Iio β, (f γ.1 γ.2).K⟩)

lemma buildState_zero (enum : Ordinal.{0} → GoodB ⊕ GoodS) :
    buildState enum 0 = stageInit := by
  unfold buildState; exact Ordinal.limitRecOn_zero _ _ _

lemma buildState_add_one (enum : Ordinal.{0} → GoodB ⊕ GoodS) (β : Ordinal.{0}) :
    buildState enum (β + 1) = stepSucc enum β (buildState enum β) := by
  unfold buildState; exact Ordinal.limitRecOn_add_one β _ _ _

lemma buildState_succ (enum : Ordinal.{0} → GoodB ⊕ GoodS) (β : Ordinal.{0}) :
    buildState enum (Order.succ β) = stepSucc enum β (buildState enum β) := by
  rw [Order.succ_eq_add_one]; exact buildState_add_one enum β

lemma buildState_limit (enum : Ordinal.{0} → GoodB ⊕ GoodS) {β : Ordinal.{0}} (hβ : Order.IsSuccLimit β) :
    buildState enum β = ⟨⋃ γ : Set.Iio β, (buildState enum γ.1).A,
                         ⋃ γ : Set.Iio β, (buildState enum γ.1).Z,
                         ⋃ γ : Set.Iio β, (buildState enum γ.1).K⟩ := by
  unfold buildState; exact Ordinal.limitRecOn_limit β _ _ _ hβ

lemma countable_Iio_of_lt_aleph1 {β : Ordinal.{0}} (hβ : β < (Cardinal.aleph.{0} 1).ord) :
    Countable (Set.Iio β) := by
  rw [← Cardinal.mk_le_aleph0_iff, Ordinal.cardinalMk_Iio]
  have hlt : β.card < (Cardinal.aleph.{0} 1 : Cardinal.{0}) := Cardinal.lt_ord.mp hβ
  have hle : β.card ≤ (ℵ₀ : Cardinal.{0}) := by
    rwa [← Cardinal.succ_aleph0, Order.lt_succ_iff] at hlt
  simpa using Cardinal.lift_le.{1, 0}.mpr hle

lemma buildState_inv_and_mono (enum : Ordinal.{0} → GoodB ⊕ GoodS) :
    ∀ α : Ordinal.{0}, α < (Cardinal.aleph.{0} 1).ord →
      StageInv (buildState enum α) ∧
      ∀ γ ≤ α, (buildState enum γ).A ⊆ (buildState enum α).A ∧
               (buildState enum γ).Z ⊆ (buildState enum α).Z ∧
               (buildState enum γ).K ⊆ (buildState enum α).K := by
  intro α
  refine Ordinal.limitRecOn α ?_ ?_ ?_
  · intro _
    rw [buildState_zero]
    refine ⟨stageInit_inv, fun γ hγ => ?_⟩
    have hγ0 : γ = 0 := le_antisymm hγ bot_le
    subst hγ0; rw [buildState_zero]; exact ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
  · intro β ih hβsucc
    have hβ : β < (Cardinal.aleph.{0} 1).ord :=
      lt_trans (by rw [← Order.succ_eq_add_one]; exact Order.lt_succ β) hβsucc
    rcases ih hβ with ⟨hInvβ, hMonoβ⟩
    rw [buildState_add_one]
    unfold stepSucc
    simp only [hInvβ, ↓reduceDIte]
    have hspec := Classical.choose_spec (exists_stage_succ (enum β) (buildState enum β) hInvβ)
    refine ⟨hspec.1, fun γ hγ => ?_⟩
    rcases eq_or_lt_of_le hγ with rfl | hlt
    · rw [buildState_add_one]; unfold stepSucc; simp only [hInvβ, ↓reduceDIte]
      exact ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
    · have hle : γ ≤ β := by rw [← Order.succ_eq_add_one] at hlt; exact Order.le_of_lt_succ hlt
      rcases hMonoβ γ hle with ⟨hA, hZ, hK⟩
      exact ⟨hA.trans hspec.2.1, hZ.trans hspec.2.2.1, hK.trans hspec.2.2.2.1⟩
  · intro β hβlim ih hβlt
    rw [buildState_limit enum hβlim]
    have hcount : Countable (Set.Iio β) := countable_Iio_of_lt_aleph1 hβlt
    have hlt_inv : ∀ γ : Set.Iio β, StageInv (buildState enum γ.1) :=
      fun γ => (ih γ.1 γ.2 (lt_trans γ.2 hβlt)).1
    have hlt_mono : ∀ {γ₁ γ₂ : Ordinal.{0}}, γ₁ ≤ γ₂ → γ₂ < β →
        (buildState enum γ₁).A ⊆ (buildState enum γ₂).A ∧
        (buildState enum γ₁).Z ⊆ (buildState enum γ₂).Z ∧
        (buildState enum γ₁).K ⊆ (buildState enum γ₂).K :=
      fun hle hlt => (ih _ hlt (lt_trans hlt hβlt)).2 _ hle
    have h0lt : (0 : Ordinal.{0}) < β := hβlim.bot_lt
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [Set.disjoint_left]
      intro x hxA hxZ
      rcases Set.mem_iUnion.mp hxA with ⟨γ₁, h1⟩
      rcases Set.mem_iUnion.mp hxZ with ⟨γ₂, h2⟩
      let γ := max γ₁.1 γ₂.1
      have hγlt : γ < β := max_lt γ₁.2 γ₂.2
      have h1' := (hlt_mono (le_max_left _ _) hγlt).1 h1
      have h2' := (hlt_mono (le_max_right _ _) hγlt).2.1 h2
      exact Set.disjoint_left.mp (hlt_inv ⟨γ, hγlt⟩).1 h1' h2'
    · intro p hpA x hx
      rcases Set.mem_iUnion.mp hpA with ⟨γ, hγ⟩
      exact Set.mem_iUnion.mpr ⟨γ, (hlt_inv γ).2.1 p hγ hx⟩
    · exact Set.countable_iUnion fun γ => (hlt_inv γ).2.2.1
    · exact Set.countable_iUnion fun γ => (hlt_inv γ).2.2.2.1
    · intro x hxZ
      rcases Set.mem_iUnion.mp hxZ with ⟨γ, hγ⟩
      rcases Set.mem_iUnion₂.mp ((hlt_inv γ).2.2.2.2.1 hγ) with ⟨K, hK, hxK⟩
      exact Set.mem_iUnion₂.mpr ⟨K, Set.mem_iUnion.mpr ⟨γ, hK⟩, hxK⟩
    · intro S hS K hK
      rcases Set.mem_iUnion.mp hK with ⟨γ, hγK⟩
      rcases (hlt_inv γ).2.2.2.2.2.1 S hS K hγK with h1 | h2 | h3
      · exact Or.inl (h1.mono (Set.inter_subset_inter_right S (Set.subset_iUnion _ γ)))
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    · exact ((hlt_inv ⟨0, h0lt⟩).2.2.2.2.2.2).trans
        (Set.subset_iUnion (fun γ : Set.Iio β => (buildState enum γ.1).Z) ⟨0, h0lt⟩)
    · intro γ hγ
      rcases eq_or_lt_of_le hγ with rfl | hlt
      · rw [buildState_limit enum hβlim]; exact ⟨Set.Subset.rfl, Set.Subset.rfl, Set.Subset.rfl⟩
      · exact ⟨Set.subset_iUnion (fun δ : Set.Iio β => (buildState enum δ.1).A) ⟨γ, hlt⟩,
               Set.subset_iUnion (fun δ : Set.Iio β => (buildState enum δ.1).Z) ⟨γ, hlt⟩,
               Set.subset_iUnion (fun δ : Set.Iio β => (buildState enum δ.1).K) ⟨γ, hlt⟩⟩

/-! ### 4. Rudin's Connected Set `M_BH ⊆ BH` and Main Theorem -/

/-- Main construction inside `BH` under CH. -/
theorem rudin_CH_in_BH (hCH : ℵ₁ = 𝔠) :
    ∃ M : Set BH, IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  -- Step 1: Under CH, build a surjection `enum : Ordinal.{0} → GoodB ⊕ GoodS` on `< (Cardinal.aleph.{0} 1).ord`!
  have hCH0 : (Cardinal.aleph.{0} 1 : Cardinal.{0}) = (𝔠 : Cardinal.{0}) := by
    apply Cardinal.lift_inj.mp
    rw [Cardinal.lift_aleph, Ordinal.lift_one, Cardinal.lift_continuum]
    exact hCH
  have hmk_Iio : Cardinal.mk (Set.Iio (Cardinal.aleph.{0} 1).ord) = Cardinal.lift.{1, 0} 𝔠 := by
    rw [Ordinal.cardinalMk_Iio, Cardinal.card_ord, hCH0]
  have hle_card : Cardinal.mk (ULift.{1} (GoodB ⊕ GoodS)) ≤
      Cardinal.mk (Set.Iio (Cardinal.aleph.{0} 1).ord) := by
    rw [Cardinal.mk_uLift, hmk_Iio]
    exact Cardinal.lift_le.{1, 0}.mpr mk_GoodB_sum_GoodS_le_continuum
  have : Nonempty (GoodB ⊕ GoodS) :=
    ⟨Sum.inl ⟨∅, Set.countable_empty, (fun _ h => nomatch h)⟩⟩
  rcases (Cardinal.le_def _ _).mp hle_card with ⟨g⟩
  let g' : GoodB ⊕ GoodS → Set.Iio (Cardinal.aleph.{0} 1).ord := fun x => g (ULift.up x)
  have hg'_inj : Function.Injective g' := fun _ _ h => ULift.up.inj (g.injective h)
  have hsurj : ∃ f : Set.Iio (Cardinal.aleph.{0} 1).ord → GoodB ⊕ GoodS, Function.Surjective f :=
    ⟨Function.invFun g', Function.invFun_surjective hg'_inj⟩
  rcases hsurj with ⟨f, hf_surj⟩
  let dflt : GoodB ⊕ GoodS := Sum.inl ⟨∅, Set.countable_empty, (fun _ h => nomatch h)⟩
  let enum : Ordinal.{0} → GoodB ⊕ GoodS := fun α =>
    if h : α < (Cardinal.aleph.{0} 1).ord then f ⟨α, h⟩ else dflt
  have henum_surj : ∀ x : GoodB ⊕ GoodS, ∃ α < (Cardinal.aleph.{0} 1).ord, enum α = x := by
    intro x
    rcases hf_surj x with ⟨⟨α, hα⟩, rfl⟩
    refine ⟨α, hα, ?_⟩
    dsimp only [enum]
    split_ifs with h
    · rfl
    · exact (h hα).elim
  -- Step 2: Define `M := ⋃ α : Iio ω₁, (buildState enum α.1).A`!
  let M : Set BH := ⋃ α : Set.Iio (Cardinal.aleph.{0} 1).ord, (buildState enum α.1).A
  have hInv (α : Ordinal.{0}) (hα : α < (Cardinal.aleph.{0} 1).ord) :=
    (buildState_inv_and_mono enum α hα).1
  have hMono {γ α : Ordinal.{0}} (hγα : γ ≤ α) (hα : α < (Cardinal.aleph.{0} 1).ord) :=
    (buildState_inv_and_mono enum α hα).2 γ hγα
  -- Key property: `M` is disjoint from `Z_α` for EVERY `α < ω₁`!
  have hM_disj_Z (α : Ordinal.{0}) (hα : α < (Cardinal.aleph.{0} 1).ord) :
      Disjoint M (buildState enum α).Z := by
    rw [Set.disjoint_left]
    intro x hxM hxZ
    rcases Set.mem_iUnion.mp hxM with ⟨⟨β, hβ⟩, hxβ⟩
    let γ := max α β
    have hγ : γ < (Cardinal.aleph 1).ord := max_lt hα hβ
    have hxA' := (hMono (le_max_right α β) hγ).1 hxβ
    have hxZ' := (hMono (le_max_left α β) hγ).2.1 hxZ
    exact Set.disjoint_left.mp (hInv γ hγ).1 hxA' hxZ'
  -- Key property: `M` meets every separating set `R`!
  have hM_hits_sep : ∀ R : Set BH, IsSeparating R → (M ∩ R).Nonempty := by
    intro R hR
    rcases rudin_lemma_4 hR with ⟨S, hSR, hSgood⟩
    rcases henum_surj (Sum.inr ⟨S, hSgood⟩) with ⟨α, hα, hαeq⟩
    have hα1 : Order.succ α < (Cardinal.aleph 1).ord := by
      have hlim : Order.IsSuccLimit (Cardinal.aleph 1).ord :=
        Cardinal.isSuccLimit_ord (le_trans (le_refl _) (Cardinal.aleph0_le_aleph 1))
      exact hlim.succ_lt hα
    have hspec := Classical.choose_spec (exists_stage_succ (enum α) (buildState enum α) (hInv α hα))
    have hEqSucc : buildState enum (Order.succ α) =
        Classical.choose (exists_stage_succ (enum α) (buildState enum α) (hInv α hα)) := by
      rw [buildState_succ]; unfold stepSucc; simp only [hInv α hα, ↓reduceDIte]
    rcases hspec.2.2.2.2.1 ⟨S, hSgood⟩ hαeq with ⟨p, hpA, hpS⟩
    rw [← hEqSucc] at hpA
    exact ⟨p, Set.mem_iUnion.mpr ⟨⟨Order.succ α, hα1⟩, hpA⟩, hSR hpS⟩
  -- Key property: `M` hits every composant in at most one point!
  have hM_one_per_comp : ∀ p ∈ M, ∀ q ∈ M, q ∈ composant p → q = p := by
    intro p hpM q hqM hqp
    by_contra hne
    rcases Set.mem_iUnion.mp hpM with ⟨⟨α, hα⟩, hpα⟩
    rcases Set.mem_iUnion.mp hqM with ⟨⟨β, hβ⟩, hqβ⟩
    let γ := max α β
    have hγ : γ < (Cardinal.aleph 1).ord := max_lt hα hβ
    have hpγ := (hMono (le_max_left α β) hγ).1 hpα
    have hqγ := (hMono (le_max_right α β) hγ).1 hqβ
    have hqZ : q ∈ (buildState enum γ).Z := (hInv γ hγ).2.1 p hpγ ⟨hqp, hne⟩
    exact Set.disjoint_left.mp (hInv γ hγ).1 hqγ hqZ
  -- Build two disjoint separating sets `{ uPt s (1/3) }` and `{ uPt s (2/3) }` to show `M.Nontrivial`!
  have hSlice_sep (θ : ℝ) (hθ : θ ∈ Set.Ioo (0 : ℝ) 1) :
      IsSeparating { p : BH | ∃ s : CantorSeq, p = uPt s θ ⟨hθ.1.le, hθ.2.le⟩ } := by
    let Sθ : Set BH := { p : BH | ∃ s : CantorSeq, p = uPt s θ ⟨hθ.1.le, hθ.2.le⟩ }
    have hcompl : Sθᶜ = sideLeft0 θ ∪ sideRight0 θ := by
      ext p
      simp only [Sθ, Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hnot
        rcases p with ⟨x, hx⟩
        rcases hx with ⟨s, t, ht, rfl⟩ | h
        · by_cases hy : 0 < py (upperArch s t)
          · have htne : t ≠ θ := fun heq => hnot ⟨s, Subtype.ext (by simp [uPt, heq])⟩
            rcases lt_or_gt_of_ne htne with hlt | hgt
            · left; left; exact ⟨hy, by rw [recoverUpperT_upperArch]; exact hlt⟩
            · right; left; exact ⟨hy, by rw [recoverUpperT_upperArch]; exact hgt⟩
          · have hy0 : py (upperArch s t) ≤ 0 := not_lt.mp hy
            have ht01 : t = 0 ∨ t = 1 := by
              have hnotoo : t ∉ Set.Ioo (0 : ℝ) 1 := by rw [← py_upperArch_pos_iff s]; exact hy
              rcases eq_or_lt_of_le ht.1 with rfl | h1
              · exact Or.inl rfl
              · rcases eq_or_lt_of_le ht.2 with rfl | h2
                · exact Or.inr rfl
                · exact (hnotoo ⟨h1, h2⟩).elim
            rcases ht01 with rfl | rfl
            · left; right; refine ⟨hy0, ?_⟩
              change px (upperArch s 0) ≤ 1 / 3
              rw [upperArch_zero, px_pt2]; exact cantorVal_le_one_third s
            · right; right; refine ⟨hy0, ?_⟩
              change 2 / 3 ≤ px (upperArch s 1)
              rw [upperArch_one, px_pt2]; linarith [cantorVal_le_one_third s]
        · rcases Set.mem_iUnion.mp h with ⟨k, s, t, ht, rfl⟩
          have hy0 := py_lowerArch_nonpos k s ht
          cases k with
          | zero =>
            right; right; refine ⟨hy0, ?_⟩
            change 2 / 3 ≤ px (lowerArch 0 s t)
            rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds s ht).1
          | succ m =>
            left; right; refine ⟨hy0, ?_⟩
            have hb := (px_lowerArch_bounds (m + 1) s ht).2
            have h3 : (3 : ℝ) ≤ (3 : ℝ) ^ (m + 1) := by
              simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_succ (Nat.zero_le m))
            exact le_trans hb (one_div_le_one_div_of_le (by norm_num) h3)
      · rintro (hL | hR) ⟨s, rfl⟩
        · have hpy := (py_upperArch_pos_iff s θ).mpr hθ
          rcases hL with ⟨_, hlt⟩ | ⟨hy, _⟩
          · rw [uPt, recoverUpperT_upperArch] at hlt; linarith
          · rw [uPt] at hy; linarith
        · have hpy := (py_upperArch_pos_iff s θ).mpr hθ
          rcases hR with ⟨_, hgt⟩ | ⟨hy, _⟩
          · rw [uPt, recoverUpperT_upperArch] at hgt; linarith
          · rw [uPt] at hy; linarith
    have hdisj : Disjoint (sideLeft0 θ) (sideRight0 θ) := by
      rw [Set.disjoint_left]; intro p h1 h2
      rcases h1 with ⟨_, ht1⟩ | ⟨hy1, hx1⟩ <;> rcases h2 with ⟨_, ht2⟩ | ⟨hy2, hx2⟩ <;> linarith
    have hLne : (sideLeft0 θ).Nonempty := ⟨originBH, Or.inr ⟨by simp [originBH], by simp [originBH]⟩⟩
    have hRne : (sideRight0 θ).Nonempty :=
      ⟨lPt 0 (fun _ => false) (1 / 2) ⟨by norm_num, by norm_num⟩,
        Or.inr ⟨py_lowerArch_nonpos 0 _ ⟨by norm_num, by norm_num⟩, by
          change 2 / 3 ≤ px (lowerArch 0 (fun _ => false) (1 / 2))
          rw [lowerArch_zero_eq]; exact (px_lowerArch1_bounds _ ⟨by norm_num, by norm_num⟩).1⟩⟩
    refine ⟨?_, sideLeft0 θ, sideRight0 θ, isOpen_sideLeft0 hθ, isOpen_sideRight0 hθ,
      hLne, hRne, hdisj, hcompl⟩
    rw [← isOpen_compl_iff, hcompl]
    exact (isOpen_sideLeft0 hθ).union (isOpen_sideRight0 hθ)
  have hM_nontriv : M.Nontrivial := by
    rcases hM_hits_sep _ (hSlice_sep (1 / 3) ⟨by norm_num, by norm_num⟩) with ⟨p₁, hp₁M, s₁, hp₁eq⟩
    rcases hM_hits_sep _ (hSlice_sep (2 / 3) ⟨by norm_num, by norm_num⟩) with ⟨p₂, hp₂M, s₂, hp₂eq⟩
    refine ⟨p₁, hp₁M, p₂, hp₂M, fun heq => ?_⟩
    have h := congrArg Subtype.val (hp₁eq.symm.trans (heq.trans hp₂eq))
    have ht := (upperArch_injective h).2
    norm_num at ht
  -- Step 3: Prove `IsConnected M` via metric `infDist` separation!
  have hM_conn : IsConnected M := by
    refine ⟨hM_nontriv.nonempty, ?_⟩
    intro U V hU hV hsub hMU hMV
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    let M₁ : Set BH := M ∩ U
    let M₂ : Set BH := M ∩ V
    have hM₁ne : M₁.Nonempty := hMU
    have hM₂ne : M₂.Nonempty := hMV
    have hM₁_notCl₂ : ∀ x ∈ M₁, x ∉ closure M₂ := by
      intro x ⟨hxM, hxU⟩ hxCl
      rcases mem_closure_iff.mp hxCl U hU hxU with ⟨y, hyU, hyM, hyV⟩
      have : y ∈ M ∩ (U ∩ V) := ⟨hyM, hyU, hyV⟩
      rw [hemp] at this; exact this
    have hM₂_notCl₁ : ∀ x ∈ M₂, x ∉ closure M₁ := by
      intro x ⟨hxM, hxV⟩ hxCl
      rcases mem_closure_iff.mp hxCl V hV hxV with ⟨y, hyV, hyM, hyU⟩
      have : y ∈ M ∩ (U ∩ V) := ⟨hyM, hyU, hyV⟩
      rw [hemp] at this; exact this
    let D : Set BH := { x | Metric.infDist x M₁ < Metric.infDist x M₂ }
    let E : Set BH := { x | Metric.infDist x M₂ < Metric.infDist x M₁ }
    let R : Set BH := (D ∪ E)ᶜ
    have hDopen : IsOpen D :=
      isOpen_lt (Metric.continuous_infDist_pt M₁) (Metric.continuous_infDist_pt M₂)
    have hEopen : IsOpen E :=
      isOpen_lt (Metric.continuous_infDist_pt M₂) (Metric.continuous_infDist_pt M₁)
    have hM₁subD : M₁ ⊆ D := by
      intro x hx
      show Metric.infDist x M₁ < Metric.infDist x M₂
      rw [Metric.infDist_zero_of_mem hx]
      exact (Metric.infDist_pos_iff_notMem_closure hM₂ne).mp (hM₁_notCl₂ x hx)
    have hM₂subE : M₂ ⊆ E := by
      intro x hx
      show Metric.infDist x M₂ < Metric.infDist x M₁
      rw [Metric.infDist_zero_of_mem hx]
      exact (Metric.infDist_pos_iff_notMem_closure hM₁ne).mp (hM₂_notCl₁ x hx)
    have hRsep : IsSeparating R :=
      ⟨(hDopen.union hEopen).isClosed_compl, D, E, hDopen, hEopen,
        hM₁ne.mono hM₁subD, hM₂ne.mono hM₂subE,
        Set.disjoint_left.mpr fun _ h1 h2 =>
          lt_asymm (show Metric.infDist _ M₁ < Metric.infDist _ M₂ from h1) h2, compl_compl _⟩
    rcases hM_hits_sep R hRsep with ⟨p, hpM, hpR⟩
    rcases hsub hpM with hpU | hpV
    · exact hpR (Or.inl (hM₁subD ⟨hpM, hpU⟩))
    · exact hpR (Or.inr (hM₂subE ⟨hpM, hpV⟩))
  -- Step 4: Every connected nontrivial `N ⊆ M` has `(M \ N).Countable`!
  refine ⟨M, hM_conn, hM_nontriv, ?_⟩
  intro N hNM hNconn hNnontriv
  by_contra hUnc
  let L : Set BH := M \ N
  -- Condensation points of `L` in second-countable `BH`!
  let Cond : Set BH := { x ∈ L | ∀ O : Set BH, IsOpen O → x ∈ O → ¬ (O ∩ L).Countable }
  have hDiffCount : (L \ Cond).Countable := by
    rcases TopologicalSpace.exists_countable_basis BH with ⟨Btop, hBcount, _, hBbasis⟩
    have hsub : L \ Cond ⊆ ⋃ U ∈ { U ∈ Btop | (U ∩ L).Countable }, (U ∩ L) := by
      rintro x ⟨hxL, hxNotC⟩
      simp only [Cond, Set.mem_ofPred_eq, not_and, not_forall, not_not] at hxNotC
      rcases hxNotC hxL with ⟨O, hO, hxO, hOLcount⟩
      rcases hBbasis.isOpen_iff.mp hO x hxO with ⟨U, hUB, hxU, hUsub⟩
      exact Set.mem_iUnion₂.mpr ⟨U, ⟨hUB, hOLcount.mono (Set.inter_subset_inter_left L hUsub)⟩, hxU, hxL⟩
    exact ((hBcount.mono fun U (h : U ∈ { U ∈ Btop | (U ∩ L).Countable }) => h.1).biUnion
      fun U (hU : U ∈ { U ∈ Btop | (U ∩ L).Countable }) => hU.2).mono hsub
  have hCondUnc : ¬ Cond.Countable := by
    intro hC
    have hLsub : L ⊆ Cond ∪ (L \ Cond) := fun x hx => by
      by_cases hxC : x ∈ Cond; exact Or.inl hxC; exact Or.inr ⟨hx, hxC⟩
    exact hUnc ((hC.union hDiffCount).mono hLsub)
  have hCondNe : Cond.Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hCondUnc (hemp ▸ Set.countable_empty)
  -- Pick a countable dense subset `B ⊆ Cond`!
  rcases TopologicalSpace.exists_countable_dense Cond with ⟨Bsub, hBsub_count, hBsub_dense⟩
  let B : Set BH := Subtype.val '' Bsub
  have hB_count : B.Countable := hBsub_count.image Subtype.val
  have hB_sub_Cond : B ⊆ Cond := by rintro _ ⟨x, _, rfl⟩; exact x.2
  have hB_sub_L : B ⊆ L := hB_sub_Cond.trans fun _ h => h.1
  have hB_sub_M : B ⊆ M := hB_sub_L.trans Set.sdiff_subset
  have hCond_sub_clB : Cond ⊆ closure B := by
    intro x hxC
    rw [mem_closure_iff]
    intro O hO hxO
    have hOsub : IsOpen ((Subtype.val : Cond → BH) ⁻¹' O) := hO.preimage continuous_subtype_val
    rcases dense_iff_inter_open.mp hBsub_dense _ hOsub ⟨⟨x, hxC⟩, hxO⟩ with ⟨y, hyO, hyB⟩
    exact ⟨y.1, hyO, y, hyB, rfl⟩
  have hB_ne : B.Nonempty := by
    rcases hCondNe with ⟨x, hxC⟩
    rcases mem_closure_iff.mp (hCond_sub_clB hxC) Set.univ isOpen_univ (Set.mem_univ x) with ⟨y, _, hyB⟩
    exact ⟨y, hyB⟩
  have hB_good : B ∈ GoodB :=
    ⟨hB_count, fun x hx y hy hcomp => hM_one_per_comp x (hB_sub_M hx) y (hB_sub_M hy) hcomp⟩
  -- Find `α < ω₁` with `enum α = Sum.inl ⟨B, hB_good⟩`!
  rcases henum_surj (Sum.inl ⟨B, hB_good⟩) with ⟨α, hα, hαeq⟩
  have hα1 : Order.succ α < (Cardinal.aleph 1).ord := by
    have hlim : Order.IsSuccLimit (Cardinal.aleph 1).ord :=
      Cardinal.isSuccLimit_ord (le_trans (le_refl _) (Cardinal.aleph0_le_aleph 1))
    exact hlim.succ_lt hα
  have hBdiff : B \ (buildState enum α).Z = B := by
    ext x; simp only [Set.mem_sdiff]
    exact ⟨fun h => h.1, fun hx => ⟨hx, fun hxZ => Set.disjoint_left.mp (hM_disj_Z α hα) (hB_sub_M hx) hxZ⟩⟩
  have hspec := Classical.choose_spec (exists_stage_succ (enum α) (buildState enum α) (hInv α hα))
  have hEqSucc : buildState enum (Order.succ α) =
      Classical.choose (exists_stage_succ (enum α) (buildState enum α) (hInv α hα)) := by
    rw [buildState_succ]; unfold stepSucc; simp only [hInv α hα, ↓reduceDIte]
  have hcase := hspec.2.2.2.2.2 ⟨B, hB_good⟩ hαeq (hBdiff.symm ▸ hB_ne)
  rw [hBdiff, ← hEqSucc] at hcase
  rcases hcase with ⟨T, hTsep, hTZ⟩ | ⟨W, hWB, hWZ⟩
  · -- Case 2(i): `T \ B ⊆ Z_{α + 1}`, so `N ⊆ Tᶜ`, hence `closure N ≠ univ`, hence `N` sits in one composant!
    have hNdisjT : Disjoint N T := by
      rw [Set.disjoint_left]
      intro x hxN hxT
      have hxNotB : x ∉ B := fun hxB => (hB_sub_L hxB).2 hxN
      exact Set.disjoint_left.mp (hM_disj_Z (Order.succ α) hα1) (hNM hxN) (hTZ ⟨hxT, hxNotB⟩)
    rcases hTsep with ⟨_, D, E, hD, hE, hDne, hEne, hDE, hTcov⟩
    have hNsub : N ⊆ D ∪ E := by
      intro x hxN; rw [← hTcov]; exact fun hxT => Set.disjoint_left.mp hNdisjT hxN hxT
    have hClProper : closure N ≠ Set.univ := by
      rcases isPreconnected_subset_left_or_right hNconn.isPreconnected hD hE hDE hNsub with hND | hNE
      · intro huniv
        rcases hEne with ⟨e, heE⟩
        have heCl : e ∈ closure N := huniv ▸ Set.mem_univ e
        rcases mem_closure_iff.mp heCl E hE heE with ⟨y, hyE, hyN⟩
        exact Set.disjoint_left.mp hDE (hND hyN) hyE
      · intro huniv
        rcases hDne with ⟨d, hdD⟩
        have hdCl : d ∈ closure N := huniv ▸ Set.mem_univ d
        rcases mem_closure_iff.mp hdCl D hD hdD with ⟨y, hyD, hyN⟩
        exact Set.disjoint_left.mp hDE hyD (hNE hyN)
    rcases proper_subcontinuum_subset_upperStrand isClosed_closure hNconn.closure hClProper with
      ⟨K, s, hKs⟩
    rcases hNnontriv with ⟨x, hxN, y, hyN, hxy⟩
    have hyComp : y ∈ composant x :=
      mem_composant_iff.mpr ⟨K, s, hKs ⟨x, subset_closure hxN, rfl⟩, hKs ⟨y, subset_closure hyN, rfl⟩⟩
    exact hxy (hM_one_per_comp x (hNM hxN) y (hNM hyN) hyComp).symm
  · -- Case 2(ii)(b): `secSet W ∩ Cond` is uncountable, contradicting `M ∩ Z_{α+1} = ∅`!
    rcases hWB with ⟨b, hbW, hbB⟩
    have hWLunc : ¬ (secSet W ∩ L).Countable := (hB_sub_Cond hbB).2 (secSet W) (isOpen_secSet W) hbW
    have hWCondUnc : ¬ (secSet W ∩ Cond).Countable := by
      intro hC
      have hsub : secSet W ∩ L ⊆ (secSet W ∩ Cond) ∪ (L \ Cond) := by
        rintro x ⟨hxW, hxL⟩
        by_cases hxC : x ∈ Cond; exact Or.inl ⟨hxW, hxC⟩; exact Or.inr ⟨hxL, hxC⟩
      exact hWLunc ((hC.union hDiffCount).mono hsub)
    have hne : ((secSet W ∩ Cond) \ (buildState enum α).A).Nonempty := by
      by_contra hemp; rw [Set.not_nonempty_iff_eq_empty] at hemp
      have hsub : secSet W ∩ Cond ⊆ (buildState enum α).A := by
        intro x hx; by_contra hnot
        have : x ∈ (secSet W ∩ Cond) \ (buildState enum α).A := ⟨hx, hnot⟩
        rw [hemp] at this; exact this
      exact hWCondUnc ((hInv α hα).2.2.1.mono hsub)
    rcases hne with ⟨x, ⟨hxW, hxC⟩, hxNotA⟩
    have hxZ : x ∈ (buildState enum (Order.succ α)).Z :=
      hWZ ⟨⟨hxW, hCond_sub_clB hxC⟩, hxNotA⟩
    exact Set.disjoint_left.mp (hM_disj_Z (Order.succ α) hα1) (hxC.1.1) hxZ

/--
Assume the continuum hypothesis. Rudin [Ru58, p. 15] constructed a connected subset $M$ of the
plane, with more than one point, such that $M\setminus N$ is at most countable for every connected
subset $N\subseteq M$ with more than one point.
-/
theorem erdos_910.variants.rudin_CH :
    (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
      ∀ N ⊆ M, IsConnected N → N.Nontrivial → (M \ N).Countable := by
  intro hCH
  rcases rudin_CH_in_BH hCH with ⟨M_BH, hMconn, hMnontriv, hMprop⟩
  refine ⟨Subtype.val '' M_BH,
    hMconn.image Subtype.val continuous_subtype_val.continuousOn,
    hMnontriv.image Subtype.val_injective, ?_⟩
  intro N hNM hNconn hNnontriv
  let N_BH : Set BH := Subtype.val ⁻¹' N
  have hN_sub : N_BH ⊆ M_BH := by
    intro x hx
    rcases hNM hx with ⟨y, hyM, hyEq⟩
    exact (Subtype.val_injective hyEq) ▸ hyM
  have hN_img : Subtype.val '' N_BH = N := by
    ext p; constructor
    · rintro ⟨x, hx, rfl⟩; exact hx
    · intro hpN
      rcases hNM hpN with ⟨x, _, rfl⟩
      exact ⟨x, hpN, rfl⟩
  have hN_conn : IsConnected N_BH := by
    refine ⟨?_, ?_⟩
    · rcases hNconn.nonempty with ⟨p, hpN⟩
      rcases hNM hpN with ⟨x, _, rfl⟩
      exact ⟨x, hpN⟩
    · intro U V hU hV hsub ⟨x, hxN, hxU⟩ ⟨y, hyN, hyV⟩
      rw [isOpen_induced_iff] at hU hV
      rcases hU with ⟨U', hU'open, rfl⟩
      rcases hV with ⟨V', hV'open, rfl⟩
      have hsub' : N ⊆ U' ∪ V' := by
        intro p hpN
        rcases hNM hpN with ⟨z, _, rfl⟩
        exact hsub hpN
      rcases hNconn.isPreconnected U' V' hU'open hV'open hsub'
          ⟨x.1, hxN, hxU⟩ ⟨y.1, hyN, hyV⟩ with ⟨p, hpN, hpU', hpV'⟩
      rcases hNM hpN with ⟨z, _, rfl⟩
      exact ⟨z, hpN, hpU', hpV'⟩
  have hN_nontriv : N_BH.Nontrivial := by
    rcases hNnontriv with ⟨p₁, hp₁, p₂, hp₂, hne⟩
    rcases hNM hp₁ with ⟨x₁, _, rfl⟩
    rcases hNM hp₂ with ⟨x₂, _, rfl⟩
    exact ⟨x₁, hp₁, x₂, hp₂, fun h => hne (congrArg Subtype.val h)⟩
  have hdiff_eq : Subtype.val '' M_BH \ N = Subtype.val '' (M_BH \ N_BH) := by
    ext p; constructor
    · rintro ⟨⟨x, hxM, rfl⟩, hxNotN⟩; exact ⟨x, ⟨hxM, hxNotN⟩, rfl⟩
    · rintro ⟨x, ⟨hxM, hxNotN⟩, rfl⟩; exact ⟨⟨x, hxM, rfl⟩, hxNotN⟩
  rw [hdiff_eq]
  exact (hMprop N_BH hN_sub hN_conn hN_nontriv).image Subtype.val

/--
Cardinality corollary of Rudin's theorem [Ru58]: under CH, there exists a nontrivial connected
subset $M \subseteq \mathbb{R}^2$ having at most $\mathfrak{c}$ nontrivial connected subsets.
-/
theorem erdos_910_rudin_card_connected :
    (ℵ₁ = 𝔠) → ∃ M : Set (EuclideanSpace ℝ (Fin 2)), IsConnected M ∧ M.Nontrivial ∧
      Cardinal.mk {N : Set (EuclideanSpace ℝ (Fin 2)) |
        N ⊆ M ∧ IsConnected N ∧ N.Nontrivial} ≤ 𝔠 := by
  intro hCH
  rcases erdos_910.variants.rudin_CH hCH with ⟨M, hMconn, hMnontriv, hMprop⟩
  refine ⟨M, hMconn, hMnontriv, ?_⟩
  let φ : { N : Set (EuclideanSpace ℝ (Fin 2)) | N ⊆ M ∧ IsConnected N ∧ N.Nontrivial } →
      { C : Set (EuclideanSpace ℝ (Fin 2)) | C.Countable } :=
    fun N => ⟨M \ N.1, hMprop N.1 N.2.1 N.2.2.1 N.2.2.2⟩
  have hinj : Function.Injective φ := by
    intro N₁ N₂ heq
    have hdiff : M \ N₁.1 = M \ N₂.1 := congrArg Subtype.val heq
    apply Subtype.ext
    ext x
    constructor
    · intro hx
      have hxM := N₁.2.1 hx
      by_contra hx2
      have : x ∈ M \ N₂.1 := ⟨hxM, hx2⟩
      rw [← hdiff] at this
      exact this.2 hx
    · intro hx
      have hxM := N₂.2.1 hx
      by_contra hx1
      have : x ∈ M \ N₁.1 := ⟨hxM, hx1⟩
      rw [hdiff] at this
      exact this.2 hx
  exact (Cardinal.mk_le_of_injective hinj).trans
    (mk_countable_subsets_le_continuum mk_euclidean2_le_continuum)

/-! ### 5. Dimension `n = 1` Positive Case (ZFC) -/

/--
Dimension $n = 1$ positive case of `erdos_910.parts.i` (in ZFC): every nontrivial connected subset
$X \subseteq \mathbb{R}^1$ contains a nontrivial connected subset $Y \subseteq X$ not homeomorphic
to $X$.
-/
theorem erdos_910_dim1_positive :
    ∀ (X : Set (EuclideanSpace ℝ (Fin 1))), IsConnected X → X.Nontrivial →
      ∃ Y ⊆ X, IsConnected Y ∧ Y.Nontrivial ∧ ¬ Nonempty (Y ≃ₜ X) := by
  intro X hXconn hXnontriv
  -- Explicit homeomorphism `e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ`!
  let e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  let I : Set ℝ := e '' X
  have hIconn : IsConnected I := hXconn.image e e.continuous.continuousOn
  have hInontriv : I.Nontrivial := hXnontriv.image e.injective
  have hIord : I.OrdConnected := hIconn.isPreconnected.ordConnected
  by_cases hcomp : IsCompact I
  · -- Compact connected nontrivial subset of `ℝ` is a closed interval `[a, b]` with `a < b`;
    -- take `Y = e.symm '' (a, b)` (non-compact, hence not homeomorphic to compact `X`)!
    let a : ℝ := sInf I
    let b : ℝ := sSup I
    have ha_mem : a ∈ I := hcomp.isClosed.csInf_mem hIconn.nonempty hcomp.bddBelow
    have hb_mem : b ∈ I := hcomp.isClosed.csSup_mem hIconn.nonempty hcomp.bddAbove
    have hab : a < b := by
      rcases hInontriv with ⟨x, hxI, y, hyI, hxy⟩
      have hx1 : a ≤ x := csInf_le hcomp.bddBelow hxI
      have hx2 : x ≤ b := le_csSup hcomp.bddAbove hxI
      have hy1 : a ≤ y := csInf_le hcomp.bddBelow hyI
      have hy2 : y ≤ b := le_csSup hcomp.bddAbove hyI
      rcases lt_or_gt_of_ne hxy with hlt | hgt <;> linarith
    have hIoo_sub : Set.Ioo a b ⊆ I :=
      Set.Ioo_subset_Icc_self.trans (hIord.out ha_mem hb_mem)
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := e.symm '' Set.Ioo a b
    have hYX : Y ⊆ X := by
      rintro _ ⟨r, hr, rfl⟩
      rcases hIoo_sub hr with ⟨x, hxX, hxEq⟩
      simpa [← hxEq] using hxX
    have hYconn : IsConnected Y :=
      (isConnected_Ioo hab).image e.symm e.symm.continuous.continuousOn
    have hYnontriv : Y.Nontrivial := by
      refine ⟨e.symm ((2 * a + b) / 3), ⟨(2 * a + b) / 3, ⟨by linarith, by linarith⟩, rfl⟩,
        e.symm ((a + 2 * b) / 3), ⟨(a + 2 * b) / 3, ⟨by linarith, by linarith⟩, rfl⟩, ?_⟩
      intro heq
      have := e.symm.injective heq
      linarith
    refine ⟨Y, hYX, hYconn, hYnontriv, ?_⟩
    rintro ⟨hhomeo⟩
    have hXcomp : IsCompact X := by
      have : X = e.symm '' I := by
        ext x; constructor
        · intro hx; exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
        · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy
      rw [this]
      exact hcomp.image e.symm.continuous
    have hYcomp_space : CompactSpace Y := by
      have : CompactSpace X := isCompact_iff_compactSpace.mp hXcomp
      exact hhomeo.symm.compactSpace
    have hYcomp : IsCompact Y := isCompact_iff_compactSpace.mpr hYcomp_space
    have hIoo_comp : IsCompact (Set.Ioo a b) := by
      have : Set.Ioo a b = e '' Y := by
        ext r; constructor
        · intro hr; exact ⟨e.symm r, ⟨r, hr, rfl⟩, e.apply_symm_apply r⟩
        · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩; simpa using hs
      rw [this]
      exact hYcomp.image e.continuous
    have ha_in_Ioo : a ∈ Set.Ioo a b := by
      rw [← hIoo_comp.isClosed.closure_eq, closure_Ioo hab.ne]
      exact ⟨le_rfl, hab.le⟩
    exact lt_irrefl a ha_in_Ioo.1
  · -- Non-compact connected nontrivial `I`: pick `a < b` in `I`, take compact `Y = e.symm '' [a, b]`!
    rcases hInontriv with ⟨x, hxI, y, hyI, hxy⟩
    let a : ℝ := min x y
    let b : ℝ := max x y
    have ha_mem : a ∈ I := by
      rcases le_total x y with hle | hle <;> simp [a, hle, hxI, hyI]
    have hb_mem : b ∈ I := by
      rcases le_total x y with hle | hle <;> simp [b, hle, hxI, hyI]
    have hab : a < b := min_lt_max.mpr hxy
    have hIcc_sub : Set.Icc a b ⊆ I := hIord.out ha_mem hb_mem
    let Y : Set (EuclideanSpace ℝ (Fin 1)) := e.symm '' Set.Icc a b
    have hYX : Y ⊆ X := by
      rintro _ ⟨r, hr, rfl⟩
      rcases hIcc_sub hr with ⟨z, hzX, hzEq⟩
      simpa [← hzEq] using hzX
    have hYconn : IsConnected Y :=
      (isConnected_Icc hab.le).image e.symm e.symm.continuous.continuousOn
    have hYnontriv : Y.Nontrivial :=
      ⟨e.symm a, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩,
       e.symm b, ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩, fun h => hab.ne (e.symm.injective h)⟩
    refine ⟨Y, hYX, hYconn, hYnontriv, ?_⟩
    rintro ⟨hhomeo⟩
    have hYcomp : IsCompact Y := isCompact_Icc.image e.symm.continuous
    have hXcomp_space : CompactSpace X := by
      have : CompactSpace Y := isCompact_iff_compactSpace.mp hYcomp
      exact hhomeo.compactSpace
    have hXcomp : IsCompact X := isCompact_iff_compactSpace.mpr hXcomp_space
    exact hcomp (hXcomp.image e.continuous)

end Erdos910
