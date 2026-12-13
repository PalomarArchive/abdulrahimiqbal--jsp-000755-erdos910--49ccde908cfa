module

public import Erdos910.Sections

/-!
# Rudin's Lemmas 1–4 inside `BH`

This module formalizes the four core separation lemmas of M. E. Rudin (1958), *Fund. Math.* 46,
Section 2, inside the tent Knaster buckethandle `BH`:
- **Lemma 1 (`rudin_lemma_1`)**: Avoiding countable collections of composants and `G(S)`-avoidable
  sets inside a separating set `S`.
- **Lemma 2 (`rudin_lemma_2`)**: Avoiding `K ⊆ secSet V` inside every `U ∈ G(S)` via strip
  decomposition `strip_decomp_14d`.
- **Lemma 4 (`rudin_lemma_4`)**: Refining any separating set `R` to a good separating set `S ⊆ R`
  (`S ∈ 𝐒`) whose open separation `(D, E)` meets every section that meets `S` (15-line regular-open
  proof `D₁ = interior (closure D)`, `E₁ = (closure D₁)ᶜ`).
- **Lemma 3 (`rudin_lemma_3`)**: Constructing a separating set `T` disjoint from `A` that is
  `G(S)`-avoidable for every separating set `S` disjoint from `B`, via nested cylinder boxes `VBox V`
  and the one-line open set `D = sideLeft V ∪ ⋃_n ⋃_{W ∈ F n} (Cyl W.w × [V.a, W.a'))`.
-/

@[expose] public section

namespace Erdos910

open scoped Topology

/-! ### 0. Cylinder-Word Partitioning & Helper Lemmas -/

/-- `G(S)`-avoidability of a set `K ⊆ BH` relative to a separating set `S`. -/
def IsGAvoidable (S K : Set BH) : Prop :=
  ∀ U : Sec, InG S U → ∃ V : Sec, secSet V ⊆ secSet U ∧ InG S V ∧ Disjoint (S ∩ secSet V) K

/-- Given a prefix `u` and a suffix `tail`, returns pairwise-disjoint cylinder words extending `u`
that partition `Cyl u \ Cyl (u ++ tail)`. -/
def cylDiffWords (u : List Bool) : List Bool → List (List Bool)
  | [] => []
  | b :: rest => (u ++ [!b]) :: cylDiffWords (u ++ [b]) rest

lemma cylDiffWords_prefix (u tail : List Bool) :
    ∀ v ∈ cylDiffWords u tail, u <+: v := by
  induction tail generalizing u with
  | nil => intro v hv; cases hv
  | cons b rest ih =>
    intro v hv
    simp only [cylDiffWords, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · exact ⟨[!b], rfl⟩
    · exact List.IsPrefix.trans ⟨[b], rfl⟩ (ih (u ++ [b]) v hv')

lemma cylDiffWords_disjoint_target (u tail : List Bool) :
    ∀ v ∈ cylDiffWords u tail, Disjoint (Cyl v) (Cyl (u ++ tail)) := by
  induction tail generalizing u with
  | nil => intro v hv; cases hv
  | cons b rest ih =>
    intro v hv
    simp only [cylDiffWords, List.mem_cons] at hv
    rcases hv with rfl | hv'
    · rw [Set.disjoint_left]
      intro s hs1 hs2
      have h1 : s u.length = !b := by
        have := hs1 ⟨u.length, by simp⟩
        simpa using this
      have h2 : s u.length = b := by
        have := hs2 ⟨u.length, by simp⟩
        simpa using this
      rw [h1] at h2; cases b <;> simp at h2
    · have h := ih (u ++ [b]) v hv'
      simpa [List.append_assoc] using h

lemma cylDiffWords_pairwise_disjoint (u tail : List Bool) :
    (cylDiffWords u tail).Pairwise (fun v₁ v₂ => Disjoint (Cyl v₁) (Cyl v₂)) := by
  induction tail generalizing u with
  | nil => exact List.Pairwise.nil
  | cons b rest ih =>
    simp only [cylDiffWords, List.pairwise_cons]
    refine ⟨?_, ih (u ++ [b])⟩
    intro v hv
    have hpre : u ++ [b] <+: v := cylDiffWords_prefix (u ++ [b]) rest v hv
    rw [Set.disjoint_left]
    intro s hs1 hs2
    have hs2' : s ∈ Cyl (u ++ [b]) := (cyl_subset_iff_prefix.mpr hpre) hs2
    have h1 : s u.length = !b := by
      have := hs1 ⟨u.length, by simp⟩; simpa using this
    have h2 : s u.length = b := by
      have := hs2' ⟨u.length, by simp⟩; simpa using this
    rw [h1] at h2; cases b <;> simp at h2

lemma cylDiffWords_partition (u tail : List Bool) :
    Cyl u = Cyl (u ++ tail) ∪ ⋃ v ∈ cylDiffWords u tail, Cyl v := by
  induction tail generalizing u with
  | nil => simp [cylDiffWords]
  | cons b rest ih =>
    ext s
    simp only [cylDiffWords, Set.mem_union, Set.mem_iUnion, List.mem_cons]
    constructor
    · intro hsu
      cases hsb : s u.length
      · cases b
        · have hs' : s ∈ Cyl (u ++ [false]) := by
            intro i
            by_cases hi : i.1 < u.length
            · have := hsu ⟨i.1, hi⟩
              simpa [List.getElem_append_left hi] using this
            · have heq : i.1 = u.length := by have := i.2; simp at this; omega
              simp [heq, hsb]
          rw [ih (u ++ [false])] at hs'
          rcases hs' with h1 | h2
          · left; simpa [List.append_assoc] using h1
          · right
            rcases Set.mem_iUnion₂.mp h2 with ⟨v, hv, hsv⟩
            exact ⟨v, Or.inr hv, hsv⟩
        · right
          refine ⟨u ++ [false], Or.inl rfl, ?_⟩
          intro i
          by_cases hi : i.1 < u.length
          · have := hsu ⟨i.1, hi⟩
            simpa [List.getElem_append_left hi] using this
          · have heq : i.1 = u.length := by have := i.2; simp at this; omega
            simp [heq, hsb]
      · cases b
        · right
          refine ⟨u ++ [true], Or.inl rfl, ?_⟩
          intro i
          by_cases hi : i.1 < u.length
          · have := hsu ⟨i.1, hi⟩
            simpa [List.getElem_append_left hi] using this
          · have heq : i.1 = u.length := by have := i.2; simp at this; omega
            simp [heq, hsb]
        · have hs' : s ∈ Cyl (u ++ [true]) := by
            intro i
            by_cases hi : i.1 < u.length
            · have := hsu ⟨i.1, hi⟩
              simpa [List.getElem_append_left hi] using this
            · have heq : i.1 = u.length := by have := i.2; simp at this; omega
              simp [heq, hsb]
          rw [ih (u ++ [true])] at hs'
          rcases hs' with h1 | h2
          · left; simpa [List.append_assoc] using h1
          · right
            rcases Set.mem_iUnion₂.mp h2 with ⟨v, hv, hsv⟩
            exact ⟨v, Or.inr hv, hsv⟩
    · rintro (hs1 | ⟨v, rfl | hv, hsv⟩)
      · exact cyl_append_subset u (b :: rest) hs1
      · exact cyl_append_subset u [!b] hsv
      · exact (cyl_subset_iff_prefix.mpr
          (List.IsPrefix.trans ⟨[b], rfl⟩ (cylDiffWords_prefix (u ++ [b]) rest v hv))) hsv

lemma prefixOf_isPrefix_of_le (s : CantorSeq) {m n : ℕ} (h : m ≤ n) :
    prefixOf s m <+: prefixOf s n := by
  refine ⟨List.ofFn fun i : Fin (n - m) => s (m + i.1), ?_⟩
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  by_cases hi : i < m
  · have hi' : i < (prefixOf s m).length := by simp; exact hi
    rw [List.getElem_append_left hi', prefixOf_getElem, prefixOf_getElem]
  · have hi' : (prefixOf s m).length ≤ i := by simp; omega
    rw [List.getElem_append_right hi', List.getElem_ofFn, prefixOf_getElem]
    congr 1; simp; omega

/-- Every prefix relation `u <+: w` can be written as `stripConcatWord u v = w`. -/
lemma exists_stripConcatWord_of_prefix {u w : List Bool} (h : u <+: w) :
    ∃ v : List Bool, stripConcatWord u v = w := by
  rcases h with ⟨tail, rfl⟩
  refine ⟨match u.getLast? with | none => tail | some b => flipWord b tail, ?_⟩
  unfold stripConcatWord
  cases hlast : u.getLast? with
  | none => rfl
  | some b =>
    dsimp only
    have hff : flipWord b (flipWord b tail) = tail := by
      unfold flipWord; rw [List.map_map]
      have : (fun x => xor b (xor b x)) = id := by funext x; cases b <;> cases x <;> rfl
      simp [Function.comp_def]
    rw [hff]

/-- Every basic cylinder `Cyl w` is uncountable! -/
lemma cyl_not_countable (w : List Bool) : ¬ (Cyl w).Countable := by
  intro hc
  have hinj : Function.Injective (fun s : CantorSeq => prependWord w s) := by
    intro s₁ s₂ h
    funext n
    have := congrFun h (w.length + n)
    simpa [prependWord] using this
  have hmaps : Set.MapsTo (fun s : CantorSeq => prependWord w s) Set.univ (Cyl w) := by
    intro s _ i
    simp [prependWord, i.2]
  have huniv : (Set.univ : Set CantorSeq).Countable :=
    hc.preimage_of_injOn (hinj.injOn) |>.mono fun s _ => hmaps (Set.mem_univ s)
  have hcard := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp huniv)
  have h2 : Cardinal.mk CantorSeq = Cardinal.continuum := by
    rw [← Cardinal.two_power_aleph0]; simp [CantorSeq]
  rw [h2] at hcard
  exact not_le_of_gt Cardinal.aleph0_lt_continuum hcard

/-! ### 1. Rudin Lemma 1 -/

/-- A single closed fiber `secFiberClosure W s` is `G(S)`-avoidable for any closed set `S`. -/
lemma secFiberClosure_isGAvoidable {S : Set BH} (hS : IsClosed S) (W : Sec) (s : CantorSeq) :
    IsGAvoidable S (secFiberClosure W s) := by
  intro U hU
  have hlift (r : ℕ) : ∀ v z, z ∈ upperStrand v → (Phi^[r] z) ∈ upperStrand (psi^[r] v) := by
    induction r with
    | zero => intro v z hz; exact hz
    | succ r ih =>
      intro v z hz
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Phi_image_upperStrand_subset _ ⟨Phi^[r] z, ih v z hz, rfl⟩
  by_cases hle : W.k ≤ U.k
  · let d := U.k - W.k
    let w : List Bool := [!(psi^[d] s 0)]
    refine ⟨U.strip w, secSet_strip_subset U w, inG_strip hS hU w, ?_⟩
    rw [Set.disjoint_left]
    rintro p ⟨_, hpV⟩ ⟨tW, htW, hW⟩
    rw [secSet_strip] at hpV
    rcases hpV with ⟨sU, hsU, tU, htU, hUeq⟩
    have h1 : (Phi^[U.k] p) ∈ upperStrand sU := by
      refine ⟨tU, ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩, ?_⟩
      rw [hUeq]; simp [secPt, uPt]
    have h2 : (Phi^[U.k] p) ∈ upperStrand (psi^[d] s) := by
      have hW0 : (Phi^[W.k] p) ∈ upperStrand s := by
        refine ⟨tW, ⟨le_trans W.ha_real.le htW.1, le_trans htW.2 W.hb_real.le⟩, ?_⟩
        rw [hW]; simp [secPt, uPt]
      have h := hlift d s _ hW0
      rwa [← Function.iterate_add_apply, show d + W.k = U.k by omega] at h
    rcases h1 with ⟨_, _, e1⟩
    rcases h2 with ⟨_, _, e2⟩
    have hseq : sU = psi^[d] s := (upperArch_injective (e1.symm.trans e2)).1
    have hbit := hsU ⟨0, by simp [w]⟩
    rw [hseq] at hbit
    simp only [w, List.getElem_cons_zero] at hbit
    cases h0 : (psi^[d] s 0) <;> simp [h0] at hbit
  · let d := W.k - U.k
    let w : List Bool := List.replicate d false ++ [!(s 0)]
    refine ⟨U.strip w, secSet_strip_subset U w, inG_strip hS hU w, ?_⟩
    rw [Set.disjoint_left]
    rintro p ⟨_, hpV⟩ ⟨tW, htW, hW⟩
    rw [secSet_strip] at hpV
    rcases hpV with ⟨sU, hsU, tU, htU, hUeq⟩
    have hsU_rep : sU ∈ Cyl (List.replicate d false) := cyl_append_subset _ _ hsU
    have h1 : ((Phi^[W.k] p).1) = upperArch (psi^[d] sU) (iterAngle (List.replicate d false) tU) := by
      rw [hUeq]
      unfold secPt
      rw [show W.k = d + U.k by omega, Function.iterate_add_apply, Phi_iter_apply_symm_iter]
      simpa [List.length_replicate] using
        Phi_iter_upperArch hsU_rep ⟨le_trans U.ha_real.le htU.1.le, le_trans htU.2.le U.hb_real.le⟩
    have h2 : ((Phi^[W.k] p).1) = upperArch s tW := by
      rw [hW]; simp [secPt, uPt]
    have hpsi_eq : psi^[d] sU = s := (upperArch_injective (h1.symm.trans h2)).1
    -- For any sequence starting with `d` `false`s, `(psi^[d] sU) n = sU (d + n)`!
    have hshift : ∀ r : ℕ, ∀ v : CantorSeq, v ∈ Cyl (List.replicate r false) →
        ∀ n : ℕ, (psi^[r] v) n = v (r + n) := by
      intro r
      induction r with
      | zero => intro v _ n; simp
      | succ r ih =>
        intro v hv n
        have hv0 : v 0 = false := by
          have := hv ⟨0, by simp⟩; simpa using this
        have hpsi_v : psi v ∈ Cyl (List.replicate r false) := by
          intro i
          have hi : i.1 < r := by simpa using i.2
          have h := hv ⟨i.1 + 1, by simp; exact hi⟩
          simp only [psi, hv0, Bool.false_xor]
          simpa using h
        rw [Function.iterate_succ_apply, ih (psi v) hpsi_v n]
        simp only [psi, hv0, Bool.false_xor]
        congr 1; omega
    have hbit0 : sU d = s 0 := by
      have := congrFun hpsi_eq 0
      rw [hshift d sU hsU_rep 0, add_zero] at this
      exact this
    have hbitW : sU d = !(s 0) := by
      have := hsU ⟨d, by simp [w]⟩
      simpa [w] using this
    rw [hbit0] at hbitW
    cases hs0 : s 0 <;> simp [hs0] at hbitW

/-- **Rudin Lemma 1**: Given a separating set `S` and a countable family `Kfam` of subsets of `BH`
such that every `K ∈ Kfam` is either a composant (`∃ q, K = composant q`) or `G(S)`-avoidable,
there exists `p ∈ S` belonging to no `K ∈ Kfam`. -/
theorem rudin_lemma_1 {S : Set BH} (hS : IsSeparating S) {Kfam : Set (Set BH)}
    (hcount : Kfam.Countable)
    (hK : ∀ K ∈ Kfam, (∃ q : BH, K = composant q) ∨ IsGAvoidable S K) :
    ∃ p ∈ S, ∀ K ∈ Kfam, p ∉ K := by
  rcases exists_inG_of_isSeparating hS with ⟨W, hW⟩
  let Efam : Set (Set BH) :=
    { K ∈ Kfam | IsGAvoidable S K } ∪
    ⋃ K ∈ { K ∈ Kfam | ∃ q : BH, K = composant q },
      ⋃ s ∈ { s : CantorSeq | (secFiberClosure W s ∩ K).Nonempty },
        { secFiberClosure W s }
  have hEcount : Efam.Countable := by
    refine (hcount.mono fun K (h : K ∈ { K ∈ Kfam | IsGAvoidable S K }) => h.1).union ?_
    refine (hcount.mono fun K (h : K ∈ { K ∈ Kfam | ∃ q : BH, K = composant q }) => h.1).biUnion fun K hKc => ?_
    rcases hKc.2 with ⟨q, rfl⟩
    exact (countable_fibers_meeting_composant W q).biUnion fun s _ => Set.countable_singleton _
  have hEavoid : ∀ E ∈ Efam, IsGAvoidable S E := by
    rintro E (⟨_, hA⟩ | hC)
    · exact hA
    · rcases Set.mem_iUnion₂.mp hC with ⟨K, _, hC'⟩
      rcases Set.mem_iUnion₂.mp hC' with ⟨s, _, rfl⟩
      exact secFiberClosure_isGAvoidable hS.1 W s
  by_cases hEne : Efam.Nonempty
  · rcases hEcount.exists_eq_range hEne with ⟨e, he⟩
    have he_avoid (n : ℕ) : IsGAvoidable S (e n) := hEavoid (e n) (he ▸ Set.mem_range_self n)
    -- Recursively nest sections `U : ℕ → Sec` with `U 0 = W`, `InG S (U n)`,
    -- `secSet (U (n + 1)) ⊆ secSet (U n)`, and `Disjoint (S ∩ secSet (U (n + 1))) (e n)`.
    let step (n : ℕ) (U : { X : Sec // InG S X }) :
        { Y : Sec // InG S Y ∧ secSet Y ⊆ secSet U.1 ∧ Disjoint (S ∩ secSet Y) (e n) } :=
      let hex := he_avoid n U.1 U.2
      ⟨Classical.choose hex,
        (Classical.choose_spec hex).2.1,
        (Classical.choose_spec hex).1,
        (Classical.choose_spec hex).2.2⟩
    let useq : ℕ → { X : Sec // InG S X } :=
      Nat.rec ⟨W, hW⟩ fun n prev => ⟨(step n prev).1, (step n prev).2.1⟩
    have hsub (n : ℕ) : secSet (useq (n + 1)).1 ⊆ secSet (useq n).1 := (step n (useq n)).2.2.1
    have hdisj (n : ℕ) : Disjoint (S ∩ secSet (useq (n + 1)).1) (e n) := (step n (useq n)).2.2.2
    let F : ℕ → Set BH := fun n => S ∩ secClosure (useq n).1
    have hFanti : Antitone F := antitone_nat_of_succ_le fun n => by
      refine Set.inter_subset_inter_right S ?_
      rw [← closure_secSet, ← closure_secSet]
      exact closure_mono (hsub n)
    have hFne (n : ℕ) : (F n).Nonempty := by
      dsimp only [F]
      rw [inG_inter_secClosure_eq (useq n).2]
      exact inG_inter_nonempty hS.1 (useq n).2
    have hFcomp (n : ℕ) : IsCompact (F n) := (isCompact_secClosure _).inter_left hS.1
    have hFclosed (n : ℕ) : IsClosed (F n) := (hFcomp n).isClosed
    rcases IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
        (fun n => hFanti (Nat.le_succ n)) hFne (hFcomp 0) hFclosed with ⟨p, hp⟩
    rw [Set.mem_iInter] at hp
    refine ⟨p, (hp 0).1, ?_⟩
    intro K hKK hpK
    rcases hK K hKK with ⟨q, rfl⟩ | hAv
    · have hpW : p ∈ secClosure W := (hp 0).2
      rcases hpW with ⟨s, t, ht, rfl⟩
      have hfib : secFiberClosure W s ∈ Efam := by
        right
        refine Set.mem_iUnion₂.mpr ⟨composant q, ⟨hKK, q, rfl⟩, ?_⟩
        refine Set.mem_iUnion₂.mpr ⟨s, ⟨secPt W s t ht, ⟨t, ht, rfl⟩, hpK⟩, Set.mem_singleton _⟩
      rw [he] at hfib
      rcases hfib with ⟨n, hn⟩
      have hpNext : secPt W s t ht ∈ S ∩ secSet (useq (n + 1)).1 := by
        rw [← inG_inter_secClosure_eq (useq (n + 1)).2]
        exact hp (n + 1)
      exact Set.disjoint_left.mp (hdisj n) hpNext (hn ▸ ⟨t, ht, rfl⟩)
    · have hKE : K ∈ Efam := Or.inl ⟨hKK, hAv⟩
      rw [he] at hKE
      rcases hKE with ⟨n, hn⟩
      have hpNext : p ∈ S ∩ secSet (useq (n + 1)).1 := by
        rw [← inG_inter_secClosure_eq (useq (n + 1)).2]
        exact hp (n + 1)
      exact Set.disjoint_left.mp (hdisj n) hpNext (hn ▸ hpK)
  · -- `Efam = ∅`: pick any `p ∈ S ∩ secSet W`!
    rcases inG_inter_nonempty hS.1 hW with ⟨p, hpS, hpW⟩
    refine ⟨p, hpS, ?_⟩
    intro K hKK hpK
    rcases hK K hKK with ⟨q, rfl⟩ | hAv
    · rcases secSet_subset_secClosure W hpW with ⟨s, t, ht, rfl⟩
      have hfib : secFiberClosure W s ∈ Efam := by
        right
        refine Set.mem_iUnion₂.mpr ⟨composant q, ⟨hKK, q, rfl⟩, ?_⟩
        refine Set.mem_iUnion₂.mpr ⟨s, ⟨secPt W s t ht, ⟨t, ht, rfl⟩, hpK⟩, Set.mem_singleton _⟩
      exact hEne ⟨_, hfib⟩
    · exact hEne ⟨K, Or.inl ⟨hKK, hAv⟩⟩

/-! ### 2. Rudin Lemma 2 -/

/-- **Rudin Lemma 2**: If `S` is closed, `V : Sec`, `K ⊆ secSet V`, and every strip `V.strip w`
of `V` contains a strip `(V.strip w).strip u` disjoint from `K ∩ S`, then `K` is `G(S)`-avoidable. -/
theorem rudin_lemma_2 {S : Set BH} (hS : IsClosed S) (V : Sec) {K : Set BH}
    (hKV : K ⊆ secSet V)
    (hstrip : ∀ w : List Bool, ∃ u : List Bool, Disjoint (secSet ((V.strip w).strip u)) (K ∩ S)) :
    IsGAvoidable S K := by
  intro U hU
  rcases strip_decomp_14d U V with ⟨Vs, hVs_strip, hVs_cov, hVs_prop⟩
  have hind : ∀ L : List Sec,
      (∀ Vi ∈ L, ∃ wi, Vi = V.strip wi) →
      (∀ Vi ∈ L, ∀ wu : List Bool, (secSet (U.strip wu) ∩ secSet Vi).Nonempty →
        ∃ wx : List Bool, ∀ wy : List Bool, ∃ wz : List Bool,
          secSet ((U.strip wu).strip wz) ∩ secSet Vi =
          secSet ((U.strip wu).strip wz) ∩ secSet ((Vi.strip wx).strip wy)) →
      ∀ wu : List Bool, ∃ w' : List Bool,
        secSet (U.strip w') ⊆ secSet (U.strip wu) ∧
        ∀ Vi ∈ L, Disjoint (secSet (U.strip w') ∩ secSet Vi) (K ∩ S) := by
    intro L
    induction L with
    | nil =>
      intro _ _ wu
      exact ⟨wu, Set.Subset.rfl, fun _ h => by cases h⟩
    | cons Vi L' ih =>
      intro hLstrip hLprop wu
      have hstep : ∃ w1 : List Bool,
          secSet (U.strip w1) ⊆ secSet (U.strip wu) ∧
          Disjoint (secSet (U.strip w1) ∩ secSet Vi) (K ∩ S) := by
        by_cases hne : (secSet (U.strip wu) ∩ secSet Vi).Nonempty
        · rcases hLstrip Vi (List.mem_cons_self ..) with ⟨wi, hVi⟩
          rcases hLprop Vi (List.mem_cons_self ..) wu hne with ⟨wx, hwx⟩
          have hViwx : Vi.strip wx = V.strip (stripConcatWord wi wx) := by
            rw [hVi, Sec.strip_strip_eq]
          rcases hstrip (stripConcatWord wi wx) with ⟨wy, hwy⟩
          rw [← hViwx] at hwy
          rcases hwx wy with ⟨wz, hwz⟩
          refine ⟨stripConcatWord wu wz, ?_, ?_⟩
          · rw [← Sec.strip_strip_eq]; exact secSet_strip_subset _ _
          · rw [← Sec.strip_strip_eq, hwz]
            exact hwy.mono_left Set.inter_subset_right
        · rw [Set.not_nonempty_iff_eq_empty] at hne
          exact ⟨wu, Set.Subset.rfl, by rw [hne]; exact Set.empty_disjoint _⟩
      rcases hstep with ⟨w1, hw1_sub, hw1_disj⟩
      rcases ih (fun Vj hVj => hLstrip Vj (List.mem_cons_of_mem _ hVj))
          (fun Vj hVj => hLprop Vj (List.mem_cons_of_mem _ hVj)) w1 with ⟨w', hw'_sub, hw'_disj⟩
      refine ⟨w', hw'_sub.trans hw1_sub, ?_⟩
      intro Vj hVj
      rcases List.mem_cons.mp hVj with rfl | hVj'
      · exact hw1_disj.mono_left (Set.inter_subset_inter_left _ hw'_sub)
      · exact hw'_disj Vj hVj'
  rcases hind Vs hVs_strip hVs_prop [] with ⟨w', _, hw'_disj⟩
  refine ⟨U.strip w', secSet_strip_subset U w', inG_strip hS hU w', ?_⟩
  rw [Set.disjoint_left]
  rintro p ⟨hpS, hpW⟩ hpK
  have hpUV : p ∈ secSet U ∩ secSet V := ⟨secSet_strip_subset U w' hpW, hKV hpK⟩
  rcases Set.mem_iUnion₂.mp (hVs_cov hpUV) with ⟨Vi, hVi, hpVi⟩
  exact Set.disjoint_left.mp (hw'_disj Vi hVi) ⟨hpW, hpVi⟩ ⟨hpK, hpS⟩

/-! ### 3. Rudin Lemma 4 (Regular-Open Refinement) -/

/-- Rudin's family `𝐒`: separating sets `S` with an open separation `Sᶜ = D ∪ E` such that
every section `U` meeting `S` meets both `D` and `E`. -/
def IsGoodSeparating (S : Set BH) : Prop :=
  IsClosed S ∧ ∃ D E : Set BH, IsOpen D ∧ IsOpen E ∧ D.Nonempty ∧ E.Nonempty ∧
    Disjoint D E ∧ Sᶜ = D ∪ E ∧
    ∀ U : Sec, (secSet U ∩ S).Nonempty → (secSet U ∩ D).Nonempty ∧ (secSet U ∩ E).Nonempty

lemma IsGoodSeparating.isSeparating {S : Set BH} (h : IsGoodSeparating S) : IsSeparating S := by
  rcases h with ⟨hcl, D, E, hD, hE, hDn, hEn, hDE, hcov, _⟩
  exact ⟨hcl, D, E, hD, hE, hDn, hEn, hDE, hcov⟩

/-- **Rudin Lemma 4**: Every separating set `R` contains a good separating set `S ⊆ R`. -/
theorem rudin_lemma_4 {R : Set BH} (hR : IsSeparating R) :
    ∃ S ⊆ R, IsGoodSeparating S := by
  rcases hR with ⟨_, D, E, hD, hE, hDne, hEne, hDE, hcov⟩
  let D₁ : Set BH := interior (closure D)
  let E₁ : Set BH := (closure D₁)ᶜ
  let S : Set BH := (D₁ ∪ E₁)ᶜ
  have hD₁ : IsOpen D₁ := isOpen_interior
  have hE₁ : IsOpen E₁ := isClosed_closure.isOpen_compl
  have hDsub : D ⊆ D₁ := interior_maximal subset_closure hD
  have hD₁disjE : Disjoint (closure D₁) E := by
    have h1 : Disjoint (closure D) E := hDE.closure_left hE
    have h2 : D₁ ⊆ closure D := interior_subset
    exact (h1.mono_left h2).closure_left hE
  have hEsub : E ⊆ E₁ := by
    intro x hxE hxCl; exact Set.disjoint_left.mp hD₁disjE hxCl hxE
  have hdisj : Disjoint D₁ E₁ := by
    rw [Set.disjoint_left]; intro x hx1 hx2; exact hx2 (subset_closure hx1)
  have hSsub : S ⊆ R := by
    intro x hxS
    by_contra hxR
    have hxDE : x ∈ D ∪ E := hcov ▸ hxR
    rcases hxDE with hxD | hxE
    · exact hxS (Or.inl (hDsub hxD))
    · exact hxS (Or.inr (hEsub hxE))
  refine ⟨S, hSsub, (hD₁.union hE₁).isClosed_compl, D₁, E₁, hD₁, hE₁,
    hDne.mono hDsub, hEne.mono hEsub, hdisj, compl_compl _, ?_⟩
  intro U ⟨p, hpU, hpS⟩
  have hp_notD₁ : p ∉ D₁ := fun h => hpS (Or.inl h)
  have hp_notE₁ : p ∉ E₁ := fun h => hpS (Or.inr h)
  have hp_clD₁ : p ∈ closure D₁ := not_not.mp hp_notE₁
  refine ⟨?_, ?_⟩
  · rcases mem_closure_iff.mp hp_clD₁ (secSet U) (isOpen_secSet U) hpU with ⟨q, hqU, hqD₁⟩
    exact ⟨q, hqU, hqD₁⟩
  · by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hUsub : secSet U ⊆ closure D := by
      intro q hqU
      have hq_notE₁ : q ∉ E₁ := fun hqE => by
        have : q ∈ secSet U ∩ E₁ := ⟨hqU, hqE⟩
        rw [hemp] at this; exact this
      have hq_clD₁ : q ∈ closure D₁ := not_not.mp hq_notE₁
      exact (closure_minimal interior_subset isClosed_closure) hq_clD₁
    exact hp_notD₁ ((interior_maximal hUsub (isOpen_secSet U)) hpU)

/-! ### 4. Rudin Lemma 3 -/

/-- Property `λ` of a section `X` relative to `(A, B)`: there exists a separating set `S` disjoint
from `A` with `X ∈ G(S)` such that every `U ∈ G(S)` meets `B`. -/
def LambdaProp (A B : Set BH) (X : Sec) : Prop :=
  ∃ S : Set BH, IsSeparating S ∧ Disjoint S A ∧ InG S X ∧
    ∀ U : Sec, InG S U → (secSet U ∩ B).Nonempty

lemma LambdaProp.strip {A B : Set BH} {X : Sec} (h : LambdaProp A B X) (w : List Bool) :
    LambdaProp A B (X.strip w) := by
  rcases h with ⟨S, hS, hSA, hX, hB⟩
  exact ⟨S, hS, hSA, inG_strip hS.1 hX w, hB⟩

lemma LambdaProp.inter_nonempty {A B : Set BH} {X : Sec} (h : LambdaProp A B X) :
    (secSet X ∩ B).Nonempty := by
  rcases h with ⟨S, _, _, hX, hB⟩
  exact hB X hX

/-- A coordinate box inside a fixed section `V`. -/
structure VBox (V : Sec) where
  w : List Bool
  a' : ℚ
  b' : ℚ
  ha' : V.a ≤ a'
  hab' : a' < b'
  hb' : b' ≤ V.b

/-- Underlying `Sec` of a `VBox V`. -/
def VBox.toSec {V : Sec} (W : VBox V) : Sec :=
  V.box W.w W.a' W.b' W.ha' W.hab' W.hb'

/-- The full box of `V`. -/
def VBox.full (V : Sec) : VBox V :=
  ⟨[], V.a, V.b, le_rfl, V.hab, le_rfl⟩

/-- Restricting a `VBox V` to a sub-cylinder word `w'`. -/
def VBox.restrictWord {V : Sec} (W : VBox V) (w' : List Bool) : VBox V :=
  ⟨w', W.a', W.b', W.ha', W.hab', W.hb'⟩

lemma VBox.full_toSec (V : Sec) : (VBox.full V).toSec = V := by
  unfold VBox.full VBox.toSec Sec.box
  rw [Sec.strip_nil]
  exact Sec.ext_fields rfl rfl rfl

lemma VBox.restrictWord_toSec_eq_strip {V : Sec} (W : VBox V) {w' : List Bool} (hpre : W.w <+: w') :
    ∃ u : List Bool, (W.restrictWord w').toSec = W.toSec.strip u := by
  rcases exists_stripConcatWord_of_prefix hpre with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  unfold VBox.restrictWord VBox.toSec Sec.box
  rw [Sec.strip_strip_eq, hu]

lemma VBox.restrictWord_lambda {A B : Set BH} {V : Sec} {W : VBox V}
    (hW : LambdaProp A B W.toSec) {w' : List Bool} (hpre : W.w <+: w') :
    LambdaProp A B (W.restrictWord w').toSec := by
  rcases W.restrictWord_toSec_eq_strip hpre with ⟨u, hu⟩
  rw [hu]
  exact hW.strip u

/-- Oriented collar of `InG S W.toSec` directly in `V`-coordinates `(s, t) ∈ Cyl W.w × (W.a', W.b')`. -/
lemma inG_vbox_oriented {V : Sec} {S : Set BH} {W : VBox V}
    (hS : IsClosed S) (hW : InG S W.toSec) :
    ∃ (AL AR : Set BH) (δV : ℝ),
      IsOpen AL ∧ IsOpen AR ∧ Disjoint AL AR ∧
      secSet W.toSec \ S = AL ∪ AR ∧
      0 < δV ∧ (W.a' : ℝ) + δV < (W.b' : ℝ) - δV ∧
      (∀ s ∈ Cyl W.w, ∀ t : ℝ, t ∈ Set.Ioo (W.a' : ℝ) (W.a' + δV) →
        ∀ htV : t ∈ Set.Icc (V.a : ℝ) (V.b : ℝ), secPt V s t htV ∈ AL) ∧
      (∀ s ∈ Cyl W.w, ∀ t : ℝ, t ∈ Set.Ioo ((W.b' : ℝ) - δV) (W.b' : ℝ) →
        ∀ htV : t ∈ Set.Icc (V.a : ℝ) (V.b : ℝ), secPt V s t htV ∈ AR) := by
  rcases hW with ⟨hdisj, A, B, hA, hB, hAB, hcov, h0, h1⟩
  rcases inG_collar hS hdisj hA hB hAB hcov h0 h1 with ⟨δ, hδ, hδmid, hAcol, hBcol⟩
  let WB := V.block W.a' W.b' W.ha' W.hab' W.hb'
  have hWtoSec : W.toSec = WB.strip W.w := rfl
  rcases iterAngle_affine W.w with ⟨c, rev, haff⟩
  have hpowpos : (0 : ℝ) < (3 : ℝ) ^ W.w.length := by positivity
  let δV : ℝ := min (δ * (3 : ℝ) ^ W.w.length / 2) (((W.b' : ℝ) - (W.a' : ℝ)) / 4)
  have hδV_pos : 0 < δV := lt_min (by positivity) (by
    have : (W.a' : ℝ) < (W.b' : ℝ) := by exact_mod_cast W.hab'
    linarith)
  have hδV_mid : (W.a' : ℝ) + δV < (W.b' : ℝ) - δV := by
    have : (W.a' : ℝ) < (W.b' : ℝ) := by exact_mod_cast W.hab'
    linarith [min_le_right (δ * (3 : ℝ) ^ W.w.length / 2) (((W.b' : ℝ) - (W.a' : ℝ)) / 4)]
  -- Match `secPt V s t` with `secPt W.toSec (psi^[W.w.length] s) (iterAngle W.w t)`!
  have hptEq (s : CantorSeq) (hs : s ∈ Cyl W.w) (t : ℝ) (ht : t ∈ Set.Icc (W.a' : ℝ) (W.b' : ℝ))
      (ht' : iterAngle W.w t ∈ Set.Icc (W.toSec.a : ℝ) (W.toSec.b : ℝ)) :
      secPt V s t ⟨le_trans (by exact_mod_cast W.ha') ht.1,
        le_trans ht.2 (by exact_mod_cast W.hb')⟩ =
      secPt W.toSec (psi^[W.w.length] s) (iterAngle W.w t) ht' := by
    have hk : W.toSec.k = W.w.length + V.k := by
      simp [VBox.toSec, Sec.box, Sec.strip, Sec.block]; omega
    apply (Phi.bijective.iterate W.toSec.k).1
    apply Subtype.ext
    have hL : ((Phi^[W.toSec.k]) (secPt V s t ⟨le_trans (by exact_mod_cast W.ha') ht.1,
        le_trans ht.2 (by exact_mod_cast W.hb')⟩)).1 =
        upperArch (psi^[W.w.length] s) (iterAngle W.w t) := by
      unfold secPt
      rw [hk, Function.iterate_add_apply, Phi_iter_apply_symm_iter]
      exact Phi_iter_upperArch hs ⟨le_trans V.ha_real.le (le_trans (by exact_mod_cast W.ha') ht.1),
        le_trans (le_trans ht.2 (by exact_mod_cast W.hb')) V.hb_real.le⟩
    have hR : ((Phi^[W.toSec.k]) (secPt W.toSec (psi^[W.w.length] s) (iterAngle W.w t) ht')).1 =
        upperArch (psi^[W.w.length] s) (iterAngle W.w t) := by simp [secPt, uPt]
    exact hL.trans hR.symm
  have hab_real : (W.a' : ℝ) < (W.b' : ℝ) := by exact_mod_cast W.hab'
  have hdelta_le : δV / (3 : ℝ) ^ W.w.length < δ := by
    have h1 : δV ≤ δ * (3 : ℝ) ^ W.w.length / 2 := min_le_left _ _
    rw [div_lt_iff₀ hpowpos]; linarith
  cases rev with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at haff
    -- `rev = false`: `iterAngle W.w` is strictly increasing!
    have ha_eq : (W.toSec.a : ℝ) = iterAngle W.w (W.a' : ℝ) := by
      have hle : iterAngleQ W.w W.a' ≤ iterAngleQ W.w W.b' := by
        have : (iterAngleQ W.w W.a' : ℝ) ≤ (iterAngleQ W.w W.b' : ℝ) := by
          rw [← iterAngle_cast, ← iterAngle_cast, haff, haff]
          have : (W.a' : ℝ) / (3 : ℝ) ^ W.w.length ≤ (W.b' : ℝ) / (3 : ℝ) ^ W.w.length :=
            div_le_div_of_nonneg_right hab_real.le hpowpos.le
          linarith
        exact_mod_cast this
      simp [VBox.toSec, Sec.box, Sec.strip, Sec.block, shrinkBounds, min_eq_left hle, iterAngle_cast]
    have hb_eq : (W.toSec.b : ℝ) = iterAngle W.w (W.b' : ℝ) := by
      have hle : iterAngleQ W.w W.a' ≤ iterAngleQ W.w W.b' := by
        have : (iterAngleQ W.w W.a' : ℝ) ≤ (iterAngleQ W.w W.b' : ℝ) := by
          rw [← iterAngle_cast, ← iterAngle_cast, haff, haff]
          have : (W.a' : ℝ) / (3 : ℝ) ^ W.w.length ≤ (W.b' : ℝ) / (3 : ℝ) ^ W.w.length :=
            div_le_div_of_nonneg_right hab_real.le hpowpos.le
          linarith
        exact_mod_cast this
      simp [VBox.toSec, Sec.box, Sec.strip, Sec.block, shrinkBounds, max_eq_right hle, iterAngle_cast]
    refine ⟨A, B, δV, hA, hB, hAB, hcov, hδV_pos, hδV_mid, ?_, ?_⟩
    · intro s hs t ht htV
      have h1 : (W.toSec.a : ℝ) < iterAngle W.w t := by
        rw [ha_eq, haff, haff]; linarith [div_lt_div_of_pos_right ht.1 hpowpos]
      have h2 : iterAngle W.w t < (W.toSec.a : ℝ) + δ := by
        rw [ha_eq, haff, haff]
        have hdiff : (t - (W.a' : ℝ)) / (3 : ℝ) ^ W.w.length < δV / (3 : ℝ) ^ W.w.length :=
          div_lt_div_of_pos_right (by linarith [ht.2]) hpowpos
        have : t / (3 : ℝ) ^ W.w.length - (W.a' : ℝ) / (3 : ℝ) ^ W.w.length =
            (t - (W.a' : ℝ)) / (3 : ℝ) ^ W.w.length := by ring
        linarith
      rw [hptEq s hs t ⟨ht.1.le, by linarith [ht.2]⟩ ⟨h1.le, by linarith⟩]
      exact hAcol (psi^[W.w.length] s) (iterAngle W.w t) ⟨h1, h2⟩
    · intro s hs t ht htV
      have h1 : (W.toSec.b : ℝ) - δ < iterAngle W.w t := by
        rw [hb_eq, haff, haff]
        have hdiff : ((W.b' : ℝ) - t) / (3 : ℝ) ^ W.w.length < δV / (3 : ℝ) ^ W.w.length :=
          div_lt_div_of_pos_right (by linarith [ht.1]) hpowpos
        have : (W.b' : ℝ) / (3 : ℝ) ^ W.w.length - t / (3 : ℝ) ^ W.w.length =
            ((W.b' : ℝ) - t) / (3 : ℝ) ^ W.w.length := by ring
        linarith
      have h2 : iterAngle W.w t < (W.toSec.b : ℝ) := by
        rw [hb_eq, haff, haff]; linarith [div_lt_div_of_pos_right ht.2 hpowpos]
      rw [hptEq s hs t ⟨by linarith [ht.1], ht.2.le⟩ ⟨by linarith, h2.le⟩]
      exact hBcol (psi^[W.w.length] s) (iterAngle W.w t) ⟨h1, h2⟩
  | true =>
    simp only [↓reduceIte, neg_one_mul, neg_div] at haff
    -- `rev = true`: `iterAngle W.w` is strictly decreasing, so `AL = B` and `AR = A`!
    have ha_eq : (W.toSec.a : ℝ) = iterAngle W.w (W.b' : ℝ) := by
      have hle : iterAngleQ W.w W.b' ≤ iterAngleQ W.w W.a' := by
        have : (iterAngleQ W.w W.b' : ℝ) ≤ (iterAngleQ W.w W.a' : ℝ) := by
          rw [← iterAngle_cast, ← iterAngle_cast, haff, haff]
          have : (W.a' : ℝ) / (3 : ℝ) ^ W.w.length ≤ (W.b' : ℝ) / (3 : ℝ) ^ W.w.length :=
            div_le_div_of_nonneg_right hab_real.le hpowpos.le
          linarith
        exact_mod_cast this
      simp [VBox.toSec, Sec.box, Sec.strip, Sec.block, shrinkBounds, min_eq_right hle, iterAngle_cast]
    have hb_eq : (W.toSec.b : ℝ) = iterAngle W.w (W.a' : ℝ) := by
      have hle : iterAngleQ W.w W.b' ≤ iterAngleQ W.w W.a' := by
        have : (iterAngleQ W.w W.b' : ℝ) ≤ (iterAngleQ W.w W.a' : ℝ) := by
          rw [← iterAngle_cast, ← iterAngle_cast, haff, haff]
          have : (W.a' : ℝ) / (3 : ℝ) ^ W.w.length ≤ (W.b' : ℝ) / (3 : ℝ) ^ W.w.length :=
            div_le_div_of_nonneg_right hab_real.le hpowpos.le
          linarith
        exact_mod_cast this
      simp [VBox.toSec, Sec.box, Sec.strip, Sec.block, shrinkBounds, max_eq_left hle, iterAngle_cast]
    refine ⟨B, A, δV, hB, hA, hAB.symm, by rw [Set.union_comm]; exact hcov, hδV_pos, hδV_mid, ?_, ?_⟩
    · intro s hs t ht htV
      have h1 : (W.toSec.b : ℝ) - δ < iterAngle W.w t := by
        rw [hb_eq, haff, haff]
        have hdiff : (t - (W.a' : ℝ)) / (3 : ℝ) ^ W.w.length < δV / (3 : ℝ) ^ W.w.length :=
          div_lt_div_of_pos_right (by linarith [ht.2]) hpowpos
        have : t / (3 : ℝ) ^ W.w.length - (W.a' : ℝ) / (3 : ℝ) ^ W.w.length =
            (t - (W.a' : ℝ)) / (3 : ℝ) ^ W.w.length := by ring
        linarith
      have h2 : iterAngle W.w t < (W.toSec.b : ℝ) := by
        rw [hb_eq, haff, haff]
        linarith [div_lt_div_of_pos_right ht.1 hpowpos]
      rw [hptEq s hs t ⟨ht.1.le, by linarith [ht.2]⟩ ⟨by linarith, h2.le⟩]
      exact hBcol (psi^[W.w.length] s) (iterAngle W.w t) ⟨h1, h2⟩
    · intro s hs t ht htV
      have h1 : (W.toSec.a : ℝ) < iterAngle W.w t := by
        rw [ha_eq, haff, haff]
        linarith [div_lt_div_of_pos_right ht.2 hpowpos]
      have h2 : iterAngle W.w t < (W.toSec.a : ℝ) + δ := by
        rw [ha_eq, haff, haff]
        have hdiff : ((W.b' : ℝ) - t) / (3 : ℝ) ^ W.w.length < δV / (3 : ℝ) ^ W.w.length :=
          div_lt_div_of_pos_right (by linarith [ht.1]) hpowpos
        have : (W.b' : ℝ) / (3 : ℝ) ^ W.w.length - t / (3 : ℝ) ^ W.w.length =
            ((W.b' : ℝ) - t) / (3 : ℝ) ^ W.w.length := by ring
        linarith
      rw [hptEq s hs t ⟨by linarith [ht.1], ht.2.le⟩ ⟨h1.le, by linarith⟩]
      exact hAcol (psi^[W.w.length] s) (iterAngle W.w t) ⟨h1, h2⟩

/-- Building `InG S X.toSec` for a sub-box `X` of `W` whose left end sits inside `AL` (or `W.a'`)
and whose right end sits inside `AR` (or `W.b'`). -/
lemma inG_subVBox {V : Sec} {S : Set BH} {W : VBox V} {AL AR : Set BH} {δV : ℝ}
    (_hS : IsClosed S) (hW : InG S W.toSec)
    (hAL : IsOpen AL) (hAR : IsOpen AR) (hdisjLR : Disjoint AL AR)
    (hcov : secSet W.toSec \ S = AL ∪ AR)
    (hδV_pos : 0 < δV) (_hδV_mid : (W.a' : ℝ) + δV < (W.b' : ℝ) - δV)
    (hLcol : ∀ s ∈ Cyl W.w, ∀ t : ℝ, t ∈ Set.Ioo (W.a' : ℝ) (W.a' + δV) →
      ∀ htV : t ∈ Set.Icc (V.a : ℝ) (V.b : ℝ), secPt V s t htV ∈ AL)
    (hRcol : ∀ s ∈ Cyl W.w, ∀ t : ℝ, t ∈ Set.Ioo ((W.b' : ℝ) - δV) (W.b' : ℝ) →
      ∀ htV : t ∈ Set.Icc (V.a : ℝ) (V.b : ℝ), secPt V s t htV ∈ AR)
    (X : VBox V) (hwpre : W.w <+: X.w) (haX : W.a' ≤ X.a') (hbX : X.b' ≤ W.b')
    (hLeft : X.a' = W.a' ∨ ∀ s ∈ Cyl X.w,
      secPt V s (X.a' : ℝ) ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩ ∈ AL)
    (hRight : X.b' = W.b' ∨ ∀ s ∈ Cyl X.w,
      secPt V s (X.b' : ℝ) ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩ ∈ AR) :
    InG S X.toSec := by
  have hXsubW : secSet X.toSec ⊆ secSet W.toSec := by
    intro p hp; rw [VBox.toSec, secSet_box] at hp ⊢
    rcases hp with ⟨s, hs, t, ht, rfl⟩
    exact ⟨s, (cyl_subset_iff_prefix.mpr hwpre) hs, t,
      ⟨lt_of_le_of_lt (by exact_mod_cast haX) ht.1, lt_of_lt_of_le ht.2 (by exact_mod_cast hbX)⟩, rfl⟩
  have hcl_inter (O : Set BH) (hO : IsOpen O) (q : BH) (hqO : q ∈ O)
      (hqCl : q ∈ closure (secSet X.toSec)) : q ∈ closure (O ∩ secSet X.toSec) := by
    rw [mem_closure_iff]
    intro U hU hqU
    rcases mem_closure_iff.mp hqCl (U ∩ O) (hU.inter hO) ⟨hqU, hqO⟩ with ⟨z, ⟨hzU, hzO⟩, hzX⟩
    exact ⟨z, hzU, hzO, hzX⟩
  have hWtoSec : W.toSec = (V.block W.a' W.b' W.ha' W.hab' W.hb').strip W.w := rfl
  have hEndL_miss : ∀ s ∈ Cyl X.w,
      secPt V s (X.a' : ℝ) ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩ ∉ S := by
    intro s hs hpS
    rcases hLeft with haEq | hL
    · have hpEndW : secPt V s (X.a' : ℝ)
          ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩ ∈ secEnds W.toSec := by
        have hEnd0W : secPt V s (W.a' : ℝ) ⟨by exact_mod_cast W.ha',
            by exact_mod_cast (W.hab'.le.trans W.hb')⟩ ∈ secEnds W.toSec := by
          rw [hWtoSec]
          rcases secEnds_strip_cases (V.block W.a' W.b' W.ha' W.hab' W.hb') W.w with ⟨h0, _⟩ | ⟨_, h1⟩
          · exact Or.inl (by rw [h0]; exact ⟨s, (cyl_subset_iff_prefix.mpr hwpre) hs, rfl⟩)
          · exact Or.inr (by rw [h1]; exact ⟨s, (cyl_subset_iff_prefix.mpr hwpre) hs, rfl⟩)
        simpa [haEq] using hEnd0W
      exact Set.disjoint_left.mp hW.1 hpS hpEndW
    · have hmem : secPt V s (X.a' : ℝ)
          ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩ ∈ secSet W.toSec \ S := by
        rw [hcov]; exact Or.inl (hL s hs)
      exact hmem.2 hpS
  have hEndR_miss : ∀ s ∈ Cyl X.w,
      secPt V s (X.b' : ℝ) ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩ ∉ S := by
    intro s hs hpS
    rcases hRight with hbEq | hR
    · have hpEndW : secPt V s (X.b' : ℝ)
          ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩ ∈ secEnds W.toSec := by
        have hEnd1W : secPt V s (W.b' : ℝ) ⟨by exact_mod_cast (W.ha'.trans W.hab'.le),
            by exact_mod_cast W.hb'⟩ ∈ secEnds W.toSec := by
          rw [hWtoSec]
          rcases secEnds_strip_cases (V.block W.a' W.b' W.ha' W.hab' W.hb') W.w with ⟨_, h1⟩ | ⟨h0, _⟩
          · exact Or.inr (by rw [h1]; exact ⟨s, (cyl_subset_iff_prefix.mpr hwpre) hs, rfl⟩)
          · exact Or.inl (by rw [h0]; exact ⟨s, (cyl_subset_iff_prefix.mpr hwpre) hs, rfl⟩)
        simpa [hbEq] using hEnd1W
      exact Set.disjoint_left.mp hW.1 hpS hpEndW
    · have hmem : secPt V s (X.b' : ℝ)
          ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩ ∈ secSet W.toSec \ S := by
        rw [hcov]; exact Or.inr (hR s hs)
      exact hmem.2 hpS
  have hEndL_cl : ∀ s ∈ Cyl X.w,
      secPt V s (X.a' : ℝ) ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩ ∈
        closure (AL ∩ secSet X.toSec) := by
    intro s hs
    rcases hLeft with haEq | hL
    · rw [mem_closure_iff]
      intro O hO hpO
      have hcont : Continuous (fun r : Set.Icc (V.a : ℝ) (V.b : ℝ) => secPt V s r.1 r.2) :=
        (continuous_secPt V).comp (continuous_const.prodMk continuous_id)
      rcases Metric.isOpen_iff.mp (hO.preimage hcont)
          ⟨X.a', ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩⟩ hpO
        with ⟨ε, hε, hball⟩
      have habX : (X.a' : ℝ) < (X.b' : ℝ) := by exact_mod_cast X.hab'
      let step := min (min (ε / 2) (δV / 2)) (((X.b' : ℝ) - X.a') / 2)
      have hstep : 0 < step := lt_min (lt_min (half_pos hε) (half_pos hδV_pos)) (by linarith)
      let t := (X.a' : ℝ) + step
      have htX : t ∈ Set.Ioo (X.a' : ℝ) (X.b' : ℝ) :=
        ⟨by linarith, by linarith [min_le_right (min (ε / 2) (δV / 2)) (((X.b' : ℝ) - X.a') / 2)]⟩
      have htW : t ∈ Set.Ioo (W.a' : ℝ) (W.a' + δV) := by
        refine ⟨by rw [← haEq]; exact htX.1, ?_⟩
        rw [← haEq]
        have hstep_δ : step ≤ δV / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hdist : dist (⟨t, ⟨le_trans (by exact_mod_cast X.ha') htX.1.le,
            le_trans htX.2.le (by exact_mod_cast X.hb')⟩⟩ : Set.Icc (V.a : ℝ) (V.b : ℝ))
          ⟨X.a', ⟨by exact_mod_cast X.ha', by exact_mod_cast (X.hab'.le.trans X.hb')⟩⟩ < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, show t - X.a' = step by ring, abs_of_pos hstep]
        have hstep_ε : step ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact ⟨secPt V s t ⟨le_trans (by exact_mod_cast X.ha') htX.1.le,
            le_trans htX.2.le (by exact_mod_cast X.hb')⟩,
        hball (Metric.mem_ball.mpr hdist),
        hLcol s ((cyl_subset_iff_prefix.mpr hwpre) hs) t htW _,
        by rw [VBox.toSec, secSet_box]; exact ⟨s, hs, t, htX, rfl⟩⟩
    · refine hcl_inter AL hAL _ (hL s hs) ?_
      rw [closure_secSet, VBox.toSec, secClosure_box]
      exact ⟨s, hs, X.a', ⟨le_rfl, by exact_mod_cast X.hab'.le⟩, rfl⟩
  have hEndR_cl : ∀ s ∈ Cyl X.w,
      secPt V s (X.b' : ℝ) ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩ ∈
        closure (AR ∩ secSet X.toSec) := by
    intro s hs
    rcases hRight with hbEq | hR
    · rw [mem_closure_iff]
      intro O hO hpO
      have hcont : Continuous (fun r : Set.Icc (V.a : ℝ) (V.b : ℝ) => secPt V s r.1 r.2) :=
        (continuous_secPt V).comp (continuous_const.prodMk continuous_id)
      rcases Metric.isOpen_iff.mp (hO.preimage hcont)
          ⟨X.b', ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩⟩ hpO
        with ⟨ε, hε, hball⟩
      have habX : (X.a' : ℝ) < (X.b' : ℝ) := by exact_mod_cast X.hab'
      let step := min (min (ε / 2) (δV / 2)) (((X.b' : ℝ) - X.a') / 2)
      have hstep : 0 < step := lt_min (lt_min (half_pos hε) (half_pos hδV_pos)) (by linarith)
      let t := (X.b' : ℝ) - step
      have htX : t ∈ Set.Ioo (X.a' : ℝ) (X.b' : ℝ) :=
        ⟨by linarith [min_le_right (min (ε / 2) (δV / 2)) (((X.b' : ℝ) - X.a') / 2)], by linarith⟩
      have htW : t ∈ Set.Ioo ((W.b' : ℝ) - δV) (W.b' : ℝ) := by
        refine ⟨?_, by rw [← hbEq]; exact htX.2⟩
        rw [← hbEq]
        have hstep_δ : step ≤ δV / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith
      have hdist : dist (⟨t, ⟨le_trans (by exact_mod_cast X.ha') htX.1.le,
            le_trans htX.2.le (by exact_mod_cast X.hb')⟩⟩ : Set.Icc (V.a : ℝ) (V.b : ℝ))
          ⟨X.b', ⟨by exact_mod_cast (X.ha'.trans X.hab'.le), by exact_mod_cast X.hb'⟩⟩ < ε := by
        rw [Subtype.dist_eq, Real.dist_eq, show t - X.b' = -step by ring, abs_neg, abs_of_pos hstep]
        have hstep_ε : step ≤ ε / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith
      exact ⟨secPt V s t ⟨le_trans (by exact_mod_cast X.ha') htX.1.le,
            le_trans htX.2.le (by exact_mod_cast X.hb')⟩,
        hball (Metric.mem_ball.mpr hdist),
        hRcol s ((cyl_subset_iff_prefix.mpr hwpre) hs) t htW _,
        by rw [VBox.toSec, secSet_box]; exact ⟨s, hs, t, htX, rfl⟩⟩
    · refine hcl_inter AR hAR _ (hR s hs) ?_
      rw [closure_secSet, VBox.toSec, secClosure_box]
      exact ⟨s, hs, X.b', ⟨by exact_mod_cast X.hab'.le, le_rfl⟩, rfl⟩
  have hcovX : secSet X.toSec \ S = (AL ∩ secSet X.toSec) ∪ (AR ∩ secSet X.toSec) := by
    ext p; constructor
    · rintro ⟨hpX, hpnotS⟩
      have hLR : p ∈ AL ∪ AR := by rw [← hcov]; exact ⟨hXsubW hpX, hpnotS⟩
      rcases hLR with hL | hR
      · exact Or.inl ⟨hL, hpX⟩
      · exact Or.inr ⟨hR, hpX⟩
    · rintro (⟨hL, hpX⟩ | ⟨hR, hpX⟩)
      · have hmem : p ∈ secSet W.toSec \ S := by rw [hcov]; exact Or.inl hL
        exact ⟨hpX, hmem.2⟩
      · have hmem : p ∈ secSet W.toSec \ S := by rw [hcov]; exact Or.inr hR
        exact ⟨hpX, hmem.2⟩
  let XB := V.block X.a' X.b' X.ha' X.hab' X.hb'
  have hXtoSec : X.toSec = XB.strip X.w := rfl
  rcases secEnds_strip_cases XB X.w with ⟨hE0, hE1⟩ | ⟨hE0, hE1⟩
  · refine ⟨?_, AL ∩ secSet X.toSec, AR ∩ secSet X.toSec,
      hAL.inter (isOpen_secSet _), hAR.inter (isOpen_secSet _),
      hdisjLR.mono Set.inter_subset_left Set.inter_subset_left, hcovX, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro p hpS hpE
      rw [hXtoSec] at hpE
      rcases hpE with h0 | h1
      · rw [hE0] at h0; rcases h0 with ⟨s, hs, rfl⟩; exact hEndL_miss s hs hpS
      · rw [hE1] at h1; rcases h1 with ⟨s, hs, rfl⟩; exact hEndR_miss s hs hpS
    · intro p hp0; rw [hXtoSec, hE0] at hp0; rcases hp0 with ⟨s, hs, rfl⟩; exact hEndL_cl s hs
    · intro p hp1; rw [hXtoSec, hE1] at hp1; rcases hp1 with ⟨s, hs, rfl⟩; exact hEndR_cl s hs
  · refine ⟨?_, AR ∩ secSet X.toSec, AL ∩ secSet X.toSec,
      hAR.inter (isOpen_secSet _), hAL.inter (isOpen_secSet _),
      hdisjLR.symm.mono Set.inter_subset_left Set.inter_subset_left,
      by rw [Set.union_comm]; exact hcovX, ?_, ?_⟩
    · rw [Set.disjoint_left]; intro p hpS hpE
      rw [hXtoSec] at hpE
      rcases hpE with h0 | h1
      · rw [hE0] at h0; rcases h0 with ⟨s, hs, rfl⟩; exact hEndR_miss s hs hpS
      · rw [hE1] at h1; rcases h1 with ⟨s, hs, rfl⟩; exact hEndL_miss s hs hpS
    · intro p hp0; rw [hXtoSec, hE0] at hp0; rcases hp0 with ⟨s, hs, rfl⟩; exact hEndR_cl s hs
    · intro p hp1; rw [hXtoSec, hE1] at hp1; rcases hp1 with ⟨s, hs, rfl⟩; exact hEndL_cl s hs

/-- **Even-step `A`-avoidance partition:** Given `W : VBox V` with `LambdaProp A B W.toSec`
and `a ∈ A`, partition `Cyl W.w` into finitely many pairwise-disjoint sub-boxes of `W`,
all retaining `LambdaProp A B` and all having `a ∉ secClosure X.toSec`! -/
lemma vbox_avoid_point_A {A B : Set BH} {V : Sec} (W : VBox V)
    (hW : LambdaProp A B W.toSec) {a : BH} (haA : a ∈ A) :
    ∃ Ls : List (VBox V),
      (∀ X ∈ Ls, W.w <+: X.w ∧ W.a' ≤ X.a' ∧ X.b' ≤ W.b' ∧
        LambdaProp A B X.toSec ∧ a ∉ secClosure X.toSec) ∧
      (Ls.Pairwise fun X₁ X₂ => Disjoint (Cyl X₁.w) (Cyl X₂.w)) ∧
      (Cyl W.w = ⋃ X ∈ Ls, Cyl X.w) := by
  by_cases haW : a ∈ secClosure W.toSec
  · rcases hW with ⟨S, hS, hSA, hInG, hB⟩
    rcases inG_vbox_oriented hS.1 hInG with
      ⟨AL, AR, δV, hAL, hAR, hdisjLR, hcov, hδV_pos, hδV_mid, hLcol, hRcol⟩
    rw [VBox.toSec, secClosure_box] at haW
    rcases haW with ⟨sa, hsa, ta, hta, haEq⟩
    have haNotS : a ∉ S := fun h => Set.disjoint_left.mp hSA h haA
    -- Case split: `ta = W.a'`, `ta = W.b'`, or `ta ∈ (W.a', W.b')`!
    rcases eq_or_lt_of_le hta.1 with htaL | htaGt
    · -- `ta = W.a'`: shrink `W.a'` to rational `a'' ∈ (W.a', W.a' + δV)`!
      obtain ⟨a'', ha1, ha2⟩ := exists_rat_btwn (show (W.a' : ℝ) < W.a' + δV by linarith)
      have ha''gt : W.a' < a'' := by exact_mod_cast ha1
      have ha''lt : a'' < W.b' := by
        have : (a'' : ℝ) < (W.b' : ℝ) := by linarith [ha2, hδV_pos, hδV_mid]
        exact_mod_cast this
      let X : VBox V := ⟨W.w, a'', W.b', W.ha'.trans ha''gt.le, ha''lt, W.hb'⟩
      have hXinG : InG S X.toSec := inG_subVBox hS.1 hInG hAL hAR hdisjLR hcov hδV_pos hδV_mid
        hLcol hRcol X (List.prefix_refl _) ha''gt.le le_rfl
        (Or.inr fun s hs => hLcol s hs (a'' : ℝ) ⟨ha1, ha2⟩ _) (Or.inl rfl)
      have haNotX : a ∉ secClosure X.toSec := by
        rw [VBox.toSec, secClosure_box]; rintro ⟨s', _, t', ht', heq⟩
        have hteq : ta = t' := (secPt_injective V (haEq.symm.trans heq)).2
        linarith [ht'.1]
      refine ⟨[X], ?_, List.pairwise_singleton _ _, by simp [X]⟩
      intro Y hY; simp only [List.mem_singleton] at hY; subst hY
      exact ⟨List.prefix_refl _, ha''gt.le, le_rfl, ⟨S, hS, hSA, hXinG, hB⟩, haNotX⟩
    · rcases eq_or_lt_of_le hta.2 with htaR | htaLt
      · -- `ta = W.b'`: shrink `W.b'` to rational `b'' ∈ (W.b' - δV, W.b')`!
        obtain ⟨b'', hb1, hb2⟩ := exists_rat_btwn (show (W.b' : ℝ) - δV < W.b' by linarith)
        have hb''gt : W.a' < b'' := by
          have : (W.a' : ℝ) < (b'' : ℝ) := by linarith [hb1, hδV_pos, hδV_mid]
          exact_mod_cast this
        have hb''lt : b'' < W.b' := by exact_mod_cast hb2
        let X : VBox V := ⟨W.w, W.a', b'', W.ha', hb''gt, hb''lt.le.trans W.hb'⟩
        have hXinG : InG S X.toSec := inG_subVBox hS.1 hInG hAL hAR hdisjLR hcov hδV_pos hδV_mid
          hLcol hRcol X (List.prefix_refl _) le_rfl hb''lt.le
          (Or.inl rfl) (Or.inr fun s hs => hRcol s hs (b'' : ℝ) ⟨hb1, hb2⟩ _)
        have haNotX : a ∉ secClosure X.toSec := by
          rw [VBox.toSec, secClosure_box]; rintro ⟨s', _, t', ht', heq⟩
          have hteq : ta = t' := (secPt_injective V (haEq.symm.trans heq)).2
          linarith [ht'.2]
        refine ⟨[X], ?_, List.pairwise_singleton _ _, by simp [X]⟩
        intro Y hY; simp only [List.mem_singleton] at hY; subst hY
        exact ⟨List.prefix_refl _, le_rfl, hb''lt.le, ⟨S, hS, hSA, hXinG, hB⟩, haNotX⟩
      · -- `ta ∈ (W.a', W.b')`: so `a ∈ AL ∪ AR`!
        have haInW : a ∈ secSet W.toSec := by
          rw [VBox.toSec, secSet_box]; exact ⟨sa, hsa, ta, ⟨htaGt, htaLt⟩, haEq⟩
        have haLR : a ∈ AL ∪ AR := by rw [← hcov]; exact ⟨haInW, haNotS⟩
        rcases haLR with haAL | haAR
        · -- `a ∈ AL`: pick `m ≥ W.w.length` and `a'' ∈ (ta, W.b')` with `Cyl (prefixOf sa m) × {a''} ⊆ AL`!
          let f : CantorSeq × Set.Icc (V.a : ℝ) (V.b : ℝ) → BH := fun x => secPt V x.1 x.2.1 x.2.2
          have hpre : IsOpen (f ⁻¹' AL) := hAL.preimage (continuous_secPt V)
          have hmem : (sa, ⟨ta, ⟨le_trans (by exact_mod_cast W.ha') hta.1,
              le_trans hta.2 (by exact_mod_cast W.hb')⟩⟩) ∈ f ⁻¹' AL := by
            show secPt V sa ta _ ∈ AL; rwa [← haEq]
          rw [isOpen_prod_iff] at hpre
          rcases hpre sa _ hmem with ⟨U₁, U₂, hU₁, hU₂, hsaU₁, htaU₂, hprod⟩
          rcases exists_cyl_subset_of_isOpen hU₁ hsaU₁ with ⟨m₀, hm₀⟩
          rcases Metric.isOpen_iff.mp hU₂ _ htaU₂ with ⟨r, hr, hball⟩
          obtain ⟨a'', ha1, ha2⟩ := exists_rat_btwn
            (show ta < min (W.b' : ℝ) (ta + r / 2) by exact lt_min htaLt (by linarith))
          have ha''gt : W.a' < a'' := by exact_mod_cast (htaGt.trans ha1)
          have ha''lt : a'' < W.b' := by exact_mod_cast (lt_of_lt_of_le ha2 (min_le_left _ _))
          have ha''U₂ : (⟨(a'' : ℝ), ⟨by exact_mod_cast (W.ha'.trans ha''gt.le),
              by exact_mod_cast (ha''lt.le.trans W.hb')⟩⟩ : Set.Icc (V.a : ℝ) (V.b : ℝ)) ∈ U₂ := by
            apply hball; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]
            linarith [min_le_right (W.b' : ℝ) (ta + r / 2)]
          let m := max m₀ W.w.length
          let wa := prefixOf sa m
          have hpre_wa : W.w <+: wa := by
            rw [← mem_cyl_iff_prefixOf.mp hsa]
            exact prefixOf_isPrefix_of_le sa (le_max_right m₀ W.w.length)
          rcases hpre_wa with ⟨tail, htail⟩
          have hwa_m₀ : Cyl wa ⊆ Cyl (prefixOf sa m₀) :=
            cyl_subset_iff_prefix.mpr (prefixOf_isPrefix_of_le sa (le_max_left m₀ W.w.length))
          let Xa : VBox V := ⟨wa, a'', W.b', W.ha'.trans ha''gt.le, ha''lt, W.hb'⟩
          have hXaInG : InG S Xa.toSec := inG_subVBox hS.1 hInG hAL hAR hdisjLR hcov hδV_pos hδV_mid
            hLcol hRcol Xa ⟨tail, htail⟩ ha''gt.le le_rfl
            (Or.inr fun s hs => hprod (Set.mk_mem_prod (hm₀ (hwa_m₀ hs)) ha''U₂)) (Or.inl rfl)
          have haNotXa : a ∉ secClosure Xa.toSec := by
            rw [VBox.toSec, secClosure_box]; rintro ⟨s', _, t', ht', heq⟩
            have hteq : ta = t' := (secPt_injective V (haEq.symm.trans heq)).2
            linarith [ht'.1]
          let Ls : List (VBox V) := Xa :: (cylDiffWords W.w tail).map W.restrictWord
          refine ⟨Ls, ?_, ?_, ?_⟩
          · intro Y hY
            simp only [Ls, List.mem_cons, List.mem_map] at hY
            rcases hY with rfl | ⟨v, hv, rfl⟩
            · exact ⟨⟨tail, htail⟩, ha''gt.le, le_rfl, ⟨S, hS, hSA, hXaInG, hB⟩, haNotXa⟩
            · have hvpre : W.w <+: v := cylDiffWords_prefix W.w tail v hv
              have hvdisj : Disjoint (Cyl v) (Cyl wa) := by
                rw [← htail]; exact cylDiffWords_disjoint_target W.w tail v hv
              have haNotY : a ∉ secClosure (W.restrictWord v).toSec := by
                rw [VBox.toSec, secClosure_box]; rintro ⟨s', hs', t', _, heq⟩
                have hseq : sa = s' := (secPt_injective V (haEq.symm.trans heq)).1
                exact Set.disjoint_left.mp hvdisj (hseq ▸ hs') (mem_cyl_prefixOf sa m)
              exact ⟨hvpre, le_rfl, le_rfl,
                (W.restrictWord_lambda ⟨S, hS, hSA, hInG, hB⟩ hvpre), haNotY⟩
          · simp only [Ls, List.pairwise_cons, List.pairwise_map]
            refine ⟨?_, (cylDiffWords_pairwise_disjoint W.w tail).imp fun h => h⟩
            intro Y hY
            rcases List.mem_map.mp hY with ⟨v, hv, rfl⟩
            have h := cylDiffWords_disjoint_target W.w tail v hv
            rw [htail] at h; exact h.symm
          · have hpart := cylDiffWords_partition W.w tail
            rw [htail] at hpart
            rw [hpart]
            ext s; simp [Ls, Xa, VBox.restrictWord]
        · -- `a ∈ AR`: pick `m ≥ W.w.length` and `b'' ∈ (W.a', ta)` with `Cyl (prefixOf sa m) × {b''} ⊆ AR`!
          let f : CantorSeq × Set.Icc (V.a : ℝ) (V.b : ℝ) → BH := fun x => secPt V x.1 x.2.1 x.2.2
          have hpre : IsOpen (f ⁻¹' AR) := hAR.preimage (continuous_secPt V)
          have hmem : (sa, ⟨ta, ⟨le_trans (by exact_mod_cast W.ha') hta.1,
              le_trans hta.2 (by exact_mod_cast W.hb')⟩⟩) ∈ f ⁻¹' AR := by
            show secPt V sa ta _ ∈ AR; rwa [← haEq]
          rw [isOpen_prod_iff] at hpre
          rcases hpre sa _ hmem with ⟨U₁, U₂, hU₁, hU₂, hsaU₁, htaU₂, hprod⟩
          rcases exists_cyl_subset_of_isOpen hU₁ hsaU₁ with ⟨m₀, hm₀⟩
          rcases Metric.isOpen_iff.mp hU₂ _ htaU₂ with ⟨r, hr, hball⟩
          obtain ⟨b'', hb1, hb2⟩ := exists_rat_btwn
            (show max (W.a' : ℝ) (ta - r / 2) < ta by exact max_lt htaGt (by linarith))
          have hb''gt : W.a' < b'' := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hb1)
          have hb''lt : b'' < W.b' := by exact_mod_cast (hb2.trans htaLt)
          have hb''U₂ : (⟨(b'' : ℝ), ⟨by exact_mod_cast (W.ha'.trans hb''gt.le),
              by exact_mod_cast (hb''lt.le.trans W.hb')⟩⟩ : Set.Icc (V.a : ℝ) (V.b : ℝ)) ∈ U₂ := by
            apply hball; rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]
            linarith [le_max_right (W.a' : ℝ) (ta - r / 2)]
          let m := max m₀ W.w.length
          let wa := prefixOf sa m
          have hpre_wa : W.w <+: wa := by
            rw [← mem_cyl_iff_prefixOf.mp hsa]
            exact prefixOf_isPrefix_of_le sa (le_max_right m₀ W.w.length)
          rcases hpre_wa with ⟨tail, htail⟩
          have hwa_m₀ : Cyl wa ⊆ Cyl (prefixOf sa m₀) :=
            cyl_subset_iff_prefix.mpr (prefixOf_isPrefix_of_le sa (le_max_left m₀ W.w.length))
          let Xa : VBox V := ⟨wa, W.a', b'', W.ha', hb''gt, hb''lt.le.trans W.hb'⟩
          have hXaInG : InG S Xa.toSec := inG_subVBox hS.1 hInG hAL hAR hdisjLR hcov hδV_pos hδV_mid
            hLcol hRcol Xa ⟨tail, htail⟩ le_rfl hb''lt.le
            (Or.inl rfl) (Or.inr fun s hs => hprod (Set.mk_mem_prod (hm₀ (hwa_m₀ hs)) hb''U₂))
          have haNotXa : a ∉ secClosure Xa.toSec := by
            rw [VBox.toSec, secClosure_box]; rintro ⟨s', _, t', ht', heq⟩
            have hteq : ta = t' := (secPt_injective V (haEq.symm.trans heq)).2
            linarith [ht'.2]
          let Ls : List (VBox V) := Xa :: (cylDiffWords W.w tail).map W.restrictWord
          refine ⟨Ls, ?_, ?_, ?_⟩
          · intro Y hY
            simp only [Ls, List.mem_cons, List.mem_map] at hY
            rcases hY with rfl | ⟨v, hv, rfl⟩
            · exact ⟨⟨tail, htail⟩, le_rfl, hb''lt.le, ⟨S, hS, hSA, hXaInG, hB⟩, haNotXa⟩
            · have hvpre : W.w <+: v := cylDiffWords_prefix W.w tail v hv
              have hvdisj : Disjoint (Cyl v) (Cyl wa) := by
                rw [← htail]; exact cylDiffWords_disjoint_target W.w tail v hv
              have haNotY : a ∉ secClosure (W.restrictWord v).toSec := by
                rw [VBox.toSec, secClosure_box]; rintro ⟨s', hs', t', _, heq⟩
                have hseq : sa = s' := (secPt_injective V (haEq.symm.trans heq)).1
                exact Set.disjoint_left.mp hvdisj (hseq ▸ hs') (mem_cyl_prefixOf sa m)
              exact ⟨hvpre, le_rfl, le_rfl,
                (W.restrictWord_lambda ⟨S, hS, hSA, hInG, hB⟩ hvpre), haNotY⟩
          · simp only [Ls, List.pairwise_cons, List.pairwise_map]
            refine ⟨?_, (cylDiffWords_pairwise_disjoint W.w tail).imp fun h => h⟩
            intro Y hY
            rcases List.mem_map.mp hY with ⟨v, hv, rfl⟩
            have h := cylDiffWords_disjoint_target W.w tail v hv
            rw [htail] at h; exact h.symm
          · have hpart := cylDiffWords_partition W.w tail
            rw [htail] at hpart
            rw [hpart]
            ext s; simp [Ls, Xa, VBox.restrictWord]
  · refine ⟨[W], ?_, List.pairwise_singleton _ _, by simp⟩
    intro Y hY; simp only [List.mem_singleton] at hY; subst hY
    exact ⟨List.prefix_refl _, le_rfl, le_rfl, hW, haW⟩

/-- Refine a `VBox V` against a target word `v`: every resulting box `Y` has either
`Disjoint (Cyl Y.w) (Cyl v)` or `v <+: Y.w`. -/
def vboxRefineWord {V : Sec} (W : VBox V) (v : List Bool) : List (VBox V) :=
  if _h : W.w <+: v then
    let tail := v.drop W.w.length
    W.restrictWord v :: (cylDiffWords W.w tail).map W.restrictWord
  else [W]

lemma vboxRefineWord_spec {A B : Set BH} {V : Sec} (W : VBox V) (v : List Bool)
    (hW : LambdaProp A B W.toSec) :
    (∀ Y ∈ vboxRefineWord W v, W.w <+: Y.w ∧ Y.a' = W.a' ∧ Y.b' = W.b' ∧
      LambdaProp A B Y.toSec ∧ (Disjoint (Cyl Y.w) (Cyl v) ∨ v <+: Y.w)) ∧
    ((vboxRefineWord W v).Pairwise fun X₁ X₂ => Disjoint (Cyl X₁.w) (Cyl X₂.w)) ∧
    (Cyl W.w = ⋃ Y ∈ vboxRefineWord W v, Cyl Y.w) := by
  unfold vboxRefineWord
  split_ifs with h
  · have htail : W.w ++ v.drop W.w.length = v := by
      rcases h with ⟨t, rfl⟩; simp
    refine ⟨?_, ?_, ?_⟩
    · intro Y hY
      simp only [List.mem_cons, List.mem_map] at hY
      rcases hY with rfl | ⟨u, hu, rfl⟩
      · exact ⟨h, rfl, rfl, W.restrictWord_lambda hW h, Or.inr (List.prefix_refl _)⟩
      · have hupre : W.w <+: u := cylDiffWords_prefix W.w _ u hu
        have hudisj : Disjoint (Cyl u) (Cyl v) := by
          rw [← htail]; exact cylDiffWords_disjoint_target W.w _ u hu
        exact ⟨hupre, rfl, rfl, W.restrictWord_lambda hW hupre, Or.inl hudisj⟩
    · simp only [List.pairwise_cons, List.pairwise_map]
      refine ⟨?_, (cylDiffWords_pairwise_disjoint W.w _).imp fun hd => hd⟩
      intro Y hY
      rcases List.mem_map.mp hY with ⟨u, hu, rfl⟩
      have hd := cylDiffWords_disjoint_target W.w _ u hu
      rw [htail] at hd; exact hd.symm
    · have hpart := cylDiffWords_partition W.w (v.drop W.w.length)
      rw [htail] at hpart; rw [hpart]
      ext s; simp [VBox.restrictWord]
  · refine ⟨?_, List.pairwise_singleton _ _, by simp⟩
    intro Y hY
    rw [List.mem_singleton] at hY
    subst Y
    refine ⟨List.prefix_refl _, rfl, rfl, hW, ?_⟩
    rcases cyl_dichotomy W.w v with hd | hsub | hsub
    · exact Or.inl hd
    · exact Or.inr (cyl_subset_iff_prefix.mp hsub)
    · exact (h (cyl_subset_iff_prefix.mp hsub)).elim

/-- **Odd-step `B`-shrinking partition:** Given `W : VBox V` with `LambdaProp A B W.toSec`
and hypothesis `h2`, pick `pW ∈ secSet W.toSec ∩ B` (`pW = secPt V sW tW`) and build a countable
pairwise-disjoint family `Gs : Set (VBox V)` partitioning `Cyl W.w \ {sW}`, all sub-boxes of `W`
retaining `LambdaProp A B`, AND containing a sequence `P : ℕ → VBox V` in `Gs` with
`secClosure (P i).toSec ⊆ Metric.ball pW (1 / (i + 1))`! -/
lemma vbox_split_odd {A B : Set BH} {V : Sec} (W : VBox V)
    (hW : LambdaProp A B W.toSec)
    (h2 : ∀ X : Sec, (secSet X ∩ B).Nonempty → ∃ u : List Bool, LambdaProp A B (X.strip u)) :
    ∃ (pW : BH) (sW : CantorSeq) (Gs : Set (VBox V)) (P : ℕ → VBox V),
      pW ∈ secSet W.toSec ∩ B ∧
      pW ∈ secFiberClosure V sW ∧
      Gs.Countable ∧
      (∀ X ∈ Gs, W.w <+: X.w ∧ W.a' ≤ X.a' ∧ X.b' ≤ W.b' ∧ LambdaProp A B X.toSec) ∧
      (∀ X₁ ∈ Gs, ∀ X₂ ∈ Gs, X₁ ≠ X₂ → Disjoint (Cyl X₁.w) (Cyl X₂.w)) ∧
      (⋃ X ∈ Gs, Cyl X.w = Cyl W.w \ {sW}) ∧
      (∀ i : ℕ, P i ∈ Gs ∧ secClosure (P i).toSec ⊆ Metric.ball pW (1 / ((i : ℝ) + 1))) := by
  classical
  rcases hW.inter_nonempty with ⟨pW, hpW_sec, hpW_B⟩
  have hpW_box := hpW_sec
  rw [VBox.toSec, secSet_box] at hpW_box
  rcases hpW_box with ⟨sW, hsW_cyl, tW, htW, hpW_eq⟩
  -- For any `m ≥ W.w.length` and `r > 0`, construct a box `P` extending `prefixOf sW m`,
  -- with `sW ∉ Cyl P.w`, `LambdaProp A B P.toSec`, `secClosure P.toSec ⊆ Metric.ball pW r`!
  have hstep_box (m : ℕ) (hm : W.w.length ≤ m) (r : ℝ) (hr : 0 < r) :
      ∃ (P : VBox V) (m' : ℕ),
        m < m' ∧
        prefixOf sW m <+: P.w ∧
        W.a' ≤ P.a' ∧ P.b' ≤ W.b' ∧
        Disjoint (Cyl P.w) (Cyl (prefixOf sW m')) ∧
        LambdaProp A B P.toSec ∧
        secClosure P.toSec ⊆ Metric.ball pW r ∧
        ∃ (Lrest : List (VBox V)),
          (∀ Y ∈ Lrest, prefixOf sW m <+: Y.w ∧ Y.a' = W.a' ∧ Y.b' = W.b' ∧
            LambdaProp A B Y.toSec) ∧
          ((P :: Lrest).Pairwise fun X₁ X₂ => Disjoint (Cyl X₁.w) (Cyl X₂.w)) ∧
          (∀ Y ∈ P :: Lrest, Disjoint (Cyl Y.w) (Cyl (prefixOf sW m'))) ∧
          (Cyl (prefixOf sW m) = Cyl (prefixOf sW m') ∪ ⋃ Y ∈ P :: Lrest, Cyl Y.w) := by
    have hWm_pre : W.w <+: prefixOf sW m := by
      rw [← mem_cyl_iff_prefixOf.mp hsW_cyl]
      exact prefixOf_isPrefix_of_le sW hm
    -- First shrink a box `Q` around `pW` inside `Metric.ball pW r ∩ secSet W.toSec`!
    have hpW_inV : pW ∈ secSet V := by
      rw [hpW_eq]; exact ⟨sW, tW, ⟨lt_of_le_of_lt (by exact_mod_cast W.ha') htW.1,
        lt_of_lt_of_le htW.2 (by exact_mod_cast W.hb')⟩, rfl⟩
    have hOopen : IsOpen (Metric.ball pW r ∩ secSet (W.restrictWord (prefixOf sW m)).toSec) :=
      Metric.isOpen_ball.inter (isOpen_secSet _)
    have hpW_O : pW ∈ Metric.ball pW r ∩ secSet (W.restrictWord (prefixOf sW m)).toSec := by
      refine ⟨Metric.mem_ball_self hr, ?_⟩
      rw [VBox.toSec, VBox.restrictWord, secSet_box]
      exact ⟨sW, mem_cyl_prefixOf sW m, tW, htW, hpW_eq⟩
    rcases exists_box_in_open hOopen hpW_inV hpW_O with
      ⟨wQ, aQ, bQ, haQ, habQ, hbQ, hpQ, hQcl_sub⟩
    -- Ensure `prefixOf sW m <+: wQ` by taking `mQ := max m wQ.length` and `wQ' := prefixOf sW mQ`!
    have hsW_wQ : sW ∈ Cyl wQ := by
      rw [secSet_box] at hpQ
      rcases hpQ with ⟨s', hs', t', _, heq⟩
      have hseq : sW = s' := (secPt_injective V (hpW_eq.symm.trans heq)).1
      exact hseq ▸ hs'
    have htW_Q : tW ∈ Set.Ioo (aQ : ℝ) (bQ : ℝ) := by
      rw [secSet_box] at hpQ
      rcases hpQ with ⟨s', _, t', ht', heq⟩
      have hteq : tW = t' := (secPt_injective V (hpW_eq.symm.trans heq)).2
      exact hteq ▸ ht'
    let mQ := max m wQ.length
    let wQ' := prefixOf sW mQ
    have hm_pre_wQ' : prefixOf sW m <+: wQ' := prefixOf_isPrefix_of_le sW (le_max_left m wQ.length)
    have hwQ_pre_wQ' : wQ <+: wQ' := by
      rw [← mem_cyl_iff_prefixOf.mp hsW_wQ]
      exact prefixOf_isPrefix_of_le sW (le_max_right m wQ.length)
    -- Intersect `[aQ, bQ]` with `[W.a', W.b']`!
    let aQ' := max W.a' aQ
    let bQ' := min W.b' bQ
    have habQ' : aQ' < bQ' := by
      have h1 : (aQ' : ℝ) < tW := by dsimp only [aQ']; push_cast; exact max_lt htW.1 htW_Q.1
      have h2 : tW < (bQ' : ℝ) := by dsimp only [bQ']; push_cast; exact lt_min htW.2 htW_Q.2
      exact_mod_cast (h1.trans h2)
    let Qbox : VBox V := ⟨wQ', aQ', bQ', W.ha'.trans (le_max_left _ _), habQ',
      (min_le_left _ _).trans W.hb'⟩
    have hpW_Qbox : pW ∈ secSet Qbox.toSec := by
      rw [VBox.toSec, secSet_box]
      refine ⟨sW, mem_cyl_prefixOf sW mQ, tW, ⟨?_, ?_⟩, hpW_eq⟩
      · dsimp only [Qbox, aQ']; push_cast; exact max_lt htW.1 htW_Q.1
      · dsimp only [Qbox, bQ']; push_cast; exact lt_min htW.2 htW_Q.2
    have hQbox_ball : secClosure Qbox.toSec ⊆ Metric.ball pW r := by
      intro q hq
      have hqOrig : q ∈ secClosure (V.box wQ aQ bQ haQ habQ hbQ) := by
        rw [VBox.toSec, secClosure_box] at hq
        rw [secClosure_box]
        rcases hq with ⟨s, hs, t, ht, rfl⟩
        exact ⟨s, (cyl_subset_iff_prefix.mpr hwQ_pre_wQ') hs, t,
          ⟨le_trans (by exact_mod_cast le_max_right W.a' aQ) ht.1,
           le_trans ht.2 (by exact_mod_cast min_le_right W.b' bQ)⟩, rfl⟩
      exact (hQcl_sub hqOrig).1.1
    -- Apply `h2` to `Qbox.toSec`!
    rcases h2 Qbox.toSec ⟨pW, hpW_Qbox, hpW_B⟩ with ⟨u, huLam⟩
    let wU := stripConcatWord wQ' u
    have hwQ'_pre_wU : wQ' <+: wU := ⟨_, rfl⟩
    let Ubox : VBox V := ⟨wU, aQ', bQ', Qbox.ha', Qbox.hab', Qbox.hb'⟩
    have hUbox_lam : LambdaProp A B Ubox.toSec := by
      have : Ubox.toSec = Qbox.toSec.strip u := by
        unfold Ubox Qbox VBox.toSec Sec.box wU
        exact (Sec.strip_strip_eq _ _ _).symm
      rwa [this]
    -- Make sure `sW ∉ Cyl wP`: if `sW ∈ Cyl wU`, extend by `[!(sW wU.length)]`!
    let wP : List Bool := if sW ∈ Cyl wU then wU ++ [!(sW wU.length)] else wU
    have hwU_pre_wP : wU <+: wP := by
      dsimp only [wP]; split_ifs
      · exact ⟨[!(sW wU.length)], rfl⟩
      · exact List.prefix_refl _
    have hsW_not_wP : sW ∉ Cyl wP := by
      dsimp only [wP]; split_ifs with hmem
      · intro h
        have hbit := h ⟨wU.length, by simp⟩
        simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_cons_zero] at hbit
        cases h0 : sW wU.length <;> simp [h0] at hbit
      · exact hmem
    have hm_pre_wP : prefixOf sW m <+: wP := hm_pre_wQ'.trans (hwQ'_pre_wU.trans hwU_pre_wP)
    let P : VBox V := ⟨wP, aQ', bQ', Qbox.ha', Qbox.hab', Qbox.hb'⟩
    have hP_lam : LambdaProp A B P.toSec := Ubox.restrictWord_lambda hUbox_lam hwU_pre_wP
    have hP_ball : secClosure P.toSec ⊆ Metric.ball pW r := by
      refine Set.Subset.trans ?_ hQbox_ball
      intro q hq; rw [VBox.toSec, secClosure_box] at hq ⊢
      rcases hq with ⟨s, hs, t, ht, rfl⟩
      exact ⟨s, (cyl_subset_iff_prefix.mpr (hwQ'_pre_wU.trans hwU_pre_wP)) hs, t, ht, rfl⟩
    -- Find the FIRST index `j` where `sW j ≠ wP[j]` (necessarily `m ≤ j < wP.length`)!
    have hex_diff : ∃ j : ℕ, ∃ hj : j < wP.length, sW j ≠ wP[j]'hj := by
      by_contra hall; push Not at hall
      exact hsW_not_wP fun i => hall i.1 i.2
    let j := Nat.find hex_diff
    have hj_spec := Nat.find_spec hex_diff
    have hj_lt : j < wP.length := hj_spec.1
    have hj_ne : sW j ≠ wP[j]'hj_lt := hj_spec.2
    have hj_ge_m : m ≤ j := by
      by_contra hlt; push Not at hlt
      rcases hm_pre_wP with ⟨tail, htail⟩
      have h1 : wP[j]'hj_lt = (prefixOf sW m)[j]'(by simp; exact hlt) := by
        simp [← htail, List.getElem_append_left (show j < (prefixOf sW m).length by simp; exact hlt)]
      rw [prefixOf_getElem] at h1
      exact hj_ne h1.symm
    have hj_agree : ∀ i : ℕ, i < j → (hi : i < wP.length) → sW i = wP[i]'hi := by
      intro i hij hi
      by_contra hne
      exact Nat.find_min hex_diff hij ⟨hi, hne⟩
    -- Set `m' := j + 1 > m`! Notice `vStar := prefixOf sW j ++ [!(sW j)]` satisfies `vStar <+: wP`!
    let m' := j + 1
    let vStar := prefixOf sW j ++ [!(sW j)]
    have hvStar_pre_wP : vStar <+: wP := by
      refine ⟨wP.drop (j + 1), ?_⟩
      apply List.ext_getElem (by simp [vStar]; omega)
      intro i h1 h2
      by_cases hi : i < j
      · have hi1 : i < (prefixOf sW j).length := by simp; exact hi
        simp only [vStar, List.append_assoc, List.getElem_append_left hi1, prefixOf_getElem]
        exact hj_agree i hi h2
      · by_cases hij : i = j
        · have hbitJ : wP[j]'hj_lt = !(sW j) := by
            cases h1' : sW j <;> cases h2' : wP[j]'hj_lt <;> simp_all
          simp only [vStar, hij]
          have hlen : (prefixOf sW j).length = j := prefixOf_length sW j
          rw [List.getElem_append_left (by simp [hlen])]
          rw [List.getElem_append_right (by omega)]
          simp only [hlen, Nat.sub_self, List.getElem_cons_zero]
          exact hbitJ.symm
        · have hi' : j + 1 ≤ i := by omega
          have hlen_v : vStar.length = j + 1 := by simp [vStar]
          simp [List.getElem_append_right (by omega : vStar.length ≤ i), hlen_v]
          congr 1; omega
    -- Partition `Cyl (prefixOf sW m)` into `Cyl (prefixOf sW m')`, `Cyl vStar`, and earlier siblings,
    -- then partition `Cyl vStar` into `Cyl wP` and `cylDiffWords vStar (wP.drop (j + 1))`!
    let tail_jm := List.ofFn fun i : Fin (j - m) => sW (m + i.1)
    have hpre_j : prefixOf sW m ++ tail_jm = prefixOf sW j := by
      apply List.ext_getElem (by simp [tail_jm]; omega)
      intro i h1 h2
      by_cases hi : i < m
      · have hi' : i < (prefixOf sW m).length := by simp; exact hi
        rw [List.getElem_append_left hi', prefixOf_getElem, prefixOf_getElem]
      · have hi' : (prefixOf sW m).length ≤ i := by simp; omega
        rw [List.getElem_append_right hi', List.getElem_ofFn, prefixOf_getElem]
        congr 1; simp; omega
    have hpre_m' : prefixOf sW j ++ [sW j] = prefixOf sW m' := by
      apply List.ext_getElem (by simp [m'])
      intro i h1 h2
      by_cases hi : i < j
      · have hi' : i < (prefixOf sW j).length := by simp; exact hi
        rw [List.getElem_append_left hi', prefixOf_getElem, prefixOf_getElem]
      · have heq : i = j := by simp [m'] at h2; omega
        have hi' : (prefixOf sW j).length ≤ i := by simp; omega
        rw [List.getElem_append_right hi', prefixOf_getElem]
        simp [heq]
    let L1 : List (List Bool) := cylDiffWords (prefixOf sW m) tail_jm
    let L2 : List (List Bool) := cylDiffWords vStar (wP.drop (j + 1))
    let Lrest : List (VBox V) := (L1 ++ L2).map W.restrictWord
    have hvStar_tail : vStar ++ wP.drop (j + 1) = wP := by
      rcases hvStar_pre_wP with ⟨t, ht⟩
      have hvlen : vStar.length = j + 1 := by simp [vStar]
      rw [← ht, ← hvlen, List.drop_left]
    have hP_disj_m' : Disjoint (Cyl wP) (Cyl (prefixOf sW m')) := by
      rw [Set.disjoint_left]
      intro s hsP hsm'
      have h1 : s j = !(sW j) := by
        have h := (cyl_subset_iff_prefix.mpr hvStar_pre_wP) hsP ⟨j, by simp [vStar]⟩
        simpa [vStar] using h
      have h2 : s j = sW j := by
        have h := hsm' ⟨j, by simp [m']⟩
        rw [prefixOf_getElem] at h
        exact h
      rw [h1] at h2; cases h0 : sW j <;> simp [h0] at h2
    have hL1_pre : ∀ v ∈ L1, prefixOf sW m <+: v := cylDiffWords_prefix _ _
    have hL1_disj_j : ∀ v ∈ L1, Disjoint (Cyl v) (Cyl (prefixOf sW j)) := by
      intro v hv; rw [← hpre_j]; exact cylDiffWords_disjoint_target _ _ v hv
    have hL2_pre_vStar : ∀ v ∈ L2, vStar <+: v := cylDiffWords_prefix _ _
    have hL2_disj_wP : ∀ v ∈ L2, Disjoint (Cyl v) (Cyl wP) := by
      intro v hv; rw [← hvStar_tail]; exact cylDiffWords_disjoint_target _ _ v hv
    have hvStar_pre_m : prefixOf sW m <+: vStar :=
      List.IsPrefix.trans ⟨tail_jm, hpre_j⟩ ⟨[!(sW j)], rfl⟩
    have hvStar_disj_m' : Disjoint (Cyl vStar) (Cyl (prefixOf sW m')) := by
      rw [Set.disjoint_left]; intro s hs1 hs2
      have h1 : s j = !(sW j) := by have := hs1 ⟨j, by simp [vStar]⟩; simpa [vStar] using this
      have h2 : s j = sW j := by
        have h := hs2 ⟨j, by simp [m']⟩
        rw [prefixOf_getElem] at h
        exact h
      rw [h1] at h2; cases h0 : sW j <;> simp [h0] at h2
    refine ⟨P, m', by omega, hm_pre_wP, le_max_left _ _, min_le_left _ _, hP_disj_m',
      hP_lam, hP_ball, Lrest, ?_, ?_, ?_, ?_⟩
    · intro Y hY
      rcases List.mem_map.mp hY with ⟨v, hv, rfl⟩
      have hv_pre_m : prefixOf sW m <+: v := by
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact hL1_pre v hv1
        · exact hvStar_pre_m.trans (hL2_pre_vStar v hv2)
      exact ⟨hv_pre_m, rfl, rfl, W.restrictWord_lambda hW (hWm_pre.trans hv_pre_m)⟩
    · simp only [List.pairwise_cons, Lrest, List.pairwise_map, List.pairwise_append]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro Y hY
        rcases List.mem_map.mp hY with ⟨v, hv, rfl⟩
        rcases List.mem_append.mp hv with hv1 | hv2
        · have h1 := hL1_disj_j v hv1
          have hsub : Cyl wP ⊆ Cyl (prefixOf sW j) :=
            cyl_subset_iff_prefix.mpr (List.IsPrefix.trans ⟨[!(sW j)], rfl⟩ hvStar_pre_wP)
          exact (h1.mono_right hsub).symm
        · exact (hL2_disj_wP v hv2).symm
      · exact cylDiffWords_pairwise_disjoint _ _
      · exact cylDiffWords_pairwise_disjoint _ _
      · intro v₁ hv₁ v₂ hv₂
        have h1 := hL1_disj_j v₁ hv₁
        have hsub : Cyl v₂ ⊆ Cyl (prefixOf sW j) :=
          cyl_subset_iff_prefix.mpr (List.IsPrefix.trans ⟨[!(sW j)], rfl⟩ (hL2_pre_vStar v₂ hv₂))
        exact h1.mono_right hsub
    · intro Y hY
      rcases List.mem_cons.mp hY with rfl | hY'
      · exact hP_disj_m'
      · rcases List.mem_map.mp hY' with ⟨v, hv, rfl⟩
        rcases List.mem_append.mp hv with hv1 | hv2
        · exact (hL1_disj_j v hv1).mono_right (cyl_subset_iff_prefix.mpr ⟨[sW j], hpre_m'⟩)
        · exact hvStar_disj_m'.mono_left (cyl_subset_iff_prefix.mpr (hL2_pre_vStar v hv2))
    · -- Partition identity: `Cyl (prefixOf sW m) = Cyl (prefixOf sW m') ∪ Cyl wP ∪ ⋃ L1 ∪ ⋃ L2`!
      have hpart1 : Cyl (prefixOf sW m) = Cyl (prefixOf sW j) ∪ ⋃ v ∈ L1, Cyl v := by
        rw [← hpre_j]; exact cylDiffWords_partition _ _
      have hpart2 : Cyl (prefixOf sW j) = Cyl (prefixOf sW m') ∪ Cyl vStar := by
        have h := cylDiffWords_partition (prefixOf sW j) [sW j]
        rw [hpre_m'] at h
        simpa [cylDiffWords, vStar] using h
      have hpart3 : Cyl vStar = Cyl wP ∪ ⋃ v ∈ L2, Cyl v := by
        rw [← hvStar_tail]; exact cylDiffWords_partition _ _
      rw [hpart1, hpart2, hpart3]
      ext s
      simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons, Lrest, List.mem_map, List.mem_append]
      constructor
      · rintro ((h1 | h2 | ⟨v, hv, hsv⟩) | ⟨v, hv, hsv⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨P, Or.inl rfl, h2⟩
        · exact Or.inr ⟨W.restrictWord v, Or.inr ⟨v, Or.inr hv, rfl⟩, hsv⟩
        · exact Or.inr ⟨W.restrictWord v, Or.inr ⟨v, Or.inl hv, rfl⟩, hsv⟩
      · rintro (h1 | ⟨Y, rfl | ⟨v, hv1 | hv2, rfl⟩, hsY⟩)
        · exact Or.inl (Or.inl h1)
        · exact Or.inl (Or.inr (Or.inl hsY))
        · exact Or.inr ⟨v, hv1, hsY⟩
        · exact Or.inl (Or.inr (Or.inr ⟨v, hv2, hsY⟩))
  -- Iterate `hstep_box` for `i = 0, 1, 2, ...` starting at `m 0 = W.w.length`!
  let stepHex (i : ℕ) (m : { m : ℕ // W.w.length ≤ m }) :=
    hstep_box m.1 m.2 (1 / ((i : ℝ) + 1)) (by positivity)
  let stepP (i : ℕ) (m : { m : ℕ // W.w.length ≤ m }) : VBox V :=
    Classical.choose (stepHex i m)
  let stepM' (i : ℕ) (m : { m : ℕ // W.w.length ≤ m }) : { m' : ℕ // W.w.length ≤ m' } :=
    let h1 := Classical.choose_spec (stepHex i m)
    ⟨Classical.choose h1, le_trans m.2 (Classical.choose_spec h1).1.le⟩
  let stepSpec (i : ℕ) (m : { m : ℕ // W.w.length ≤ m }) :=
    Classical.choose_spec (Classical.choose_spec (stepHex i m))
  let stepLrest (i : ℕ) (m : { m : ℕ // W.w.length ≤ m }) : List (VBox V) :=
    Classical.choose (stepSpec i m).2.2.2.2.2.2.2
  let stepLspec (i : ℕ) (m : { m : ℕ // W.w.length ≤ m }) :=
    Classical.choose_spec (stepSpec i m).2.2.2.2.2.2.2
  let mSeq : ℕ → { m : ℕ // W.w.length ≤ m } :=
    Nat.rec ⟨W.w.length, le_rfl⟩ fun i prev => stepM' i prev
  let Pseq : ℕ → VBox V := fun i => stepP i (mSeq i)
  let Lseq : ℕ → List (VBox V) := fun i => Pseq i :: stepLrest i (mSeq i)
  let Gs : Set (VBox V) := ⋃ i : ℕ, { X | X ∈ Lseq i }
  have hm_lt (i : ℕ) : (mSeq i).1 < (mSeq (i + 1)).1 := (stepSpec i (mSeq i)).1
  have hm_strict : StrictMono (fun i => (mSeq i).1) := strictMono_nat_of_lt_succ hm_lt
  have hm_ge (i : ℕ) : i ≤ (mSeq i).1 := by
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => have := hm_lt i; omega
  have hm_pre_W (i : ℕ) : W.w <+: prefixOf sW (mSeq i).1 := by
    have h1 := prefixOf_isPrefix_of_le sW (mSeq i).2
    rwa [mem_cyl_iff_prefixOf.mp hsW_cyl] at h1
  have hpre_mono {i j : ℕ} (hij : i ≤ j) : prefixOf sW (mSeq i).1 <+: prefixOf sW (mSeq j).1 :=
    prefixOf_isPrefix_of_le sW (hm_strict.monotone hij)
  have hL_pre (i : ℕ) : ∀ Y ∈ Lseq i, prefixOf sW (mSeq i).1 <+: Y.w := by
    intro Y hY
    rcases List.mem_cons.mp hY with rfl | hY'
    · exact (stepSpec i (mSeq i)).2.1
    · exact ((stepLspec i (mSeq i)).1 Y hY').1
  have hL_disj_next (i : ℕ) : ∀ Y ∈ Lseq i, Disjoint (Cyl Y.w) (Cyl (prefixOf sW (mSeq (i + 1)).1)) :=
    (stepLspec i (mSeq i)).2.2.1
  have hL_part (i : ℕ) :
      Cyl (prefixOf sW (mSeq i).1) = Cyl (prefixOf sW (mSeq (i + 1)).1) ∪ ⋃ Y ∈ Lseq i, Cyl Y.w :=
    (stepLspec i (mSeq i)).2.2.2
  refine ⟨pW, sW, Gs, Pseq, ⟨hpW_sec, hpW_B⟩,
    ⟨tW, ⟨le_trans (by exact_mod_cast W.ha') htW.1.le,
      le_trans htW.2.le (by exact_mod_cast W.hb')⟩, hpW_eq⟩,
    Set.countable_iUnion fun i => (Lseq i).finite_toSet.countable, ?_, ?_, ?_, ?_⟩
  · -- Sub-box and `LambdaProp`
    intro X hX
    rcases Set.mem_iUnion.mp hX with ⟨i, hi⟩
    rcases List.mem_cons.mp hi with rfl | hrest
    · exact ⟨(hm_pre_W i).trans (stepSpec i (mSeq i)).2.1,
        (stepSpec i (mSeq i)).2.2.1, (stepSpec i (mSeq i)).2.2.2.1,
        (stepSpec i (mSeq i)).2.2.2.2.2.1⟩
    · have h := (stepLspec i (mSeq i)).1 X hrest
      exact ⟨(hm_pre_W i).trans h.1, h.2.1.symm.le, h.2.2.1.le, h.2.2.2⟩
  · -- Pairwise disjointness across all `i, j`!
    intro X₁ hX₁ X₂ hX₂ hne
    rcases Set.mem_iUnion.mp hX₁ with ⟨i, hi⟩
    rcases Set.mem_iUnion.mp hX₂ with ⟨j, hj⟩
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · have hsub : Cyl X₂.w ⊆ Cyl (prefixOf sW (mSeq (i + 1)).1) :=
        cyl_subset_iff_prefix.mpr ((hpre_mono (Nat.succ_le_of_lt hlt)).trans (hL_pre j X₂ hj))
      exact (hL_disj_next i X₁ hi).mono_right hsub
    · have hpw := (stepLspec i (mSeq i)).2.1
      -- Since `Pairwise` on `Lseq i` holds for symmetric `Disjoint`, distinct elements are disjoint!
      have hsymm : ∀ (L : List (VBox V)), L.Pairwise (fun a b => Disjoint (Cyl a.w) (Cyl b.w)) →
          ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (Cyl a.w) (Cyl b.w) := by
        intro L hL
        induction hL with
        | nil => intro _ ha; cases ha
        | cons hhd _ ih =>
          intro a ha b hb hab
          rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
          · exact (hab rfl).elim
          · exact hhd b hb'
          · exact (hhd a ha').symm
          · exact ih a ha' b hb' hab
      exact hsymm (Lseq i) hpw X₁ hi X₂ hj hne
    · have hsub : Cyl X₁.w ⊆ Cyl (prefixOf sW (mSeq (j + 1)).1) :=
        cyl_subset_iff_prefix.mpr ((hpre_mono (Nat.succ_le_of_lt hgt)).trans (hL_pre i X₁ hi))
      exact ((hL_disj_next j X₂ hj).mono_right hsub).symm
  · -- Exact partition `⋃ X ∈ Gs, Cyl X.w = Cyl W.w \ {sW}`!
    ext s
    simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_singleton_iff, Gs]
    constructor
    · rintro ⟨X, ⟨i, hi⟩, hsX⟩
      refine ⟨(cyl_subset_iff_prefix.mpr ((hm_pre_W i).trans (hL_pre i X hi))) hsX, ?_⟩
      rintro rfl
      exact Set.disjoint_left.mp (hL_disj_next i X hi) hsX (mem_cyl_prefixOf s _)
    · rintro ⟨hsW', hsne⟩
      -- Since `s ≠ sW`, `s ∉ Cyl (prefixOf sW (mSeq k).1)` for some `k`!
      have hex_out : ∃ k : ℕ, s ∉ Cyl (prefixOf sW (mSeq k).1) := by
        by_contra hall; push Not at hall
        apply hsne; funext n
        have hn : n < (mSeq (n + 1)).1 := by have := hm_ge (n + 1); omega
        have h' := hall (n + 1) ⟨n, by simp; exact hn⟩
        rw [prefixOf_getElem] at h'
        exact h'
      let k := Nat.find hex_out
      have hk_out : s ∉ Cyl (prefixOf sW (mSeq k).1) := Nat.find_spec hex_out
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0] at hk_out
        have h0eq : prefixOf sW (mSeq 0).1 = W.w := mem_cyl_iff_prefixOf.mp hsW_cyl
        rw [h0eq] at hk_out
        exact hk_out hsW'
      have hk_in : s ∈ Cyl (prefixOf sW (mSeq (k - 1)).1) :=
        not_not.mp (Nat.find_min hex_out (by omega))
      rw [hL_part (k - 1), show k - 1 + 1 = k by omega] at hk_in
      rcases hk_in with hnext | hU
      · exact (hk_out hnext).elim
      · rcases Set.mem_iUnion₂.mp hU with ⟨X, hXL, hsX⟩
        exact ⟨X, ⟨k - 1, hXL⟩, hsX⟩
  · intro i
    exact ⟨Set.mem_iUnion.mpr ⟨i, List.mem_cons_self ..⟩, (stepSpec i (mSeq i)).2.2.2.2.2.2.1⟩

/-- **Rudin Lemma 3**: Given countable subsets `A, B ⊆ BH` with no composant meeting both,
`originBH ∉ B`, `B.Nonempty`, and property (2), there exists a separating set `T` disjoint
from `A` that is `G(S)`-avoidable for every separating set `S` disjoint from `B`. -/
theorem rudin_lemma_3 {A B : Set BH}
    (hAcount : A.Countable) (_hBcount : B.Countable)
    (hnoComp : ∀ a ∈ A, ∀ b ∈ B, b ∉ composant a)
    (h0B : originBH ∉ B) (hBne : B.Nonempty)
    (h2 : ∀ W : Sec, (secSet W ∩ B).Nonempty →
      ∃ w : List Bool, LambdaProp A B (W.strip w)) :
    ∃ T : Set BH, IsSeparating T ∧ Disjoint T A ∧
      ∀ S : Set BH, IsSeparating S → Disjoint S B → IsGAvoidable S T := by
  -- Step 1: Pick starting section `V` with `LambdaProp A B V`!
  rcases hBne with ⟨b₀, hb₀B⟩
  have hb₀_ne : b₀ ≠ originBH := fun h => h0B (h ▸ hb₀B)
  rcases exists_sec_in_open isOpen_univ (Set.mem_univ b₀) hb₀_ne with ⟨W₀, hb₀W₀, _⟩
  rcases h2 W₀ ⟨b₀, hb₀W₀, hb₀B⟩ with ⟨w₀, hVlam⟩
  let V : Sec := W₀.strip w₀
  -- Enumerate `A` (as `Option BH`) and all cylinder words `List Bool`!
  have hexA : ∃ aSeq : ℕ → Option BH,
      (∀ k a, aSeq k = some a → a ∈ A) ∧ (∀ a ∈ A, ∃ k, aSeq k = some a) := by
    by_cases hAne : A.Nonempty
    · rcases hAcount.exists_eq_range hAne with ⟨e, he⟩
      refine ⟨fun k => some (e k), ?_, ?_⟩
      · intro k a h; injection h with h; subst h; rw [he]; exact Set.mem_range_self k
      · intro a ha; rw [he] at ha; rcases ha with ⟨k, rfl⟩; exact ⟨k, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hAne
      refine ⟨fun _ => none, fun _ _ h => ?_, fun a ha => ?_⟩
      · cases h
      · rw [hAne] at ha; cases ha
  rcases hexA with ⟨aSeq, haSeq_mem, haSeq_surj⟩
  have hListCount : (Set.univ : Set (List Bool)).Countable := Set.to_countable _
  rcases hListCount.exists_eq_range ⟨[], Set.mem_univ _⟩ with ⟨vSeq, hvSeq⟩
  -- Step 2: Build the nested families `F : ℕ → Set (VBox V)` with all invariants packaged!
  let Inv (n : ℕ) (Fn : Set (VBox V)) : Prop :=
    Fn.Countable ∧
    (∀ W ∈ Fn, LambdaProp A B W.toSec) ∧
    (∀ W₁ ∈ Fn, ∀ W₂ ∈ Fn, W₁ ≠ W₂ → Disjoint (Cyl W₁.w) (Cyl W₂.w)) ∧
    ((⋃ W ∈ Fn, Cyl W.w)ᶜ : Set CantorSeq).Countable ∧
    (∀ s : CantorSeq, s ∉ ⋃ W ∈ Fn, Cyl W.w → (secFiberClosure V s ∩ B).Nonempty)
  -- Helper: even-to-odd transition (`2k → 2k + 1`)
  have hEvenStep (k : ℕ) (Fn : Set (VBox V)) (hFn : Inv (2 * k) Fn) :
      ∃ Fn' : Set (VBox V),
        Inv (2 * k + 1) Fn' ∧
        (∀ W' ∈ Fn', ∃ W ∈ Fn, W.w <+: W'.w ∧ W.a' ≤ W'.a' ∧ W'.b' ≤ W.b') ∧
        (∀ a, aSeq k = some a → ∀ W' ∈ Fn', a ∉ secClosure W'.toSec) ∧
        (∀ W' ∈ Fn', Disjoint (Cyl W'.w) (Cyl (vSeq k)) ∨ vSeq k <+: W'.w) := by
    have hboxStep (W : VBox V) (hW : LambdaProp A B W.toSec) :
        ∃ Ls : List (VBox V),
          (∀ X ∈ Ls, W.w <+: X.w ∧ W.a' ≤ X.a' ∧ X.b' ≤ W.b' ∧ LambdaProp A B X.toSec ∧
            (∀ a, aSeq k = some a → a ∉ secClosure X.toSec) ∧
            (Disjoint (Cyl X.w) (Cyl (vSeq k)) ∨ vSeq k <+: X.w)) ∧
          (Ls.Pairwise fun X₁ X₂ => Disjoint (Cyl X₁.w) (Cyl X₂.w)) ∧
          (Cyl W.w = ⋃ X ∈ Ls, Cyl X.w) := by
      -- First avoid `aSeq k` (if `some a`), then refine each piece against `vSeq k`!
      have hL1 : ∃ L1 : List (VBox V),
          (∀ X ∈ L1, W.w <+: X.w ∧ W.a' ≤ X.a' ∧ X.b' ≤ W.b' ∧ LambdaProp A B X.toSec ∧
            (∀ a, aSeq k = some a → a ∉ secClosure X.toSec)) ∧
          (L1.Pairwise fun X₁ X₂ => Disjoint (Cyl X₁.w) (Cyl X₂.w)) ∧
          (Cyl W.w = ⋃ X ∈ L1, Cyl X.w) := by
        cases hAk : aSeq k with
        | none =>
          refine ⟨[W], ?_, List.pairwise_singleton _ _, by simp⟩
          intro X hX; simp only [List.mem_singleton] at hX; subst hX
          exact ⟨List.prefix_refl _, le_rfl, le_rfl, hW, fun _ h => by cases h⟩
        | some a =>
          rcases vbox_avoid_point_A W hW (haSeq_mem k a hAk) with ⟨L1, h1, h2', h3⟩
          refine ⟨L1, fun X hX => ?_, h2', h3⟩
          have hX1 := h1 X hX
          refine ⟨hX1.1, hX1.2.1, hX1.2.2.1, hX1.2.2.2.1, fun a' ha' => ?_⟩
          have : a' = a := Option.some.inj ha'.symm
          exact this ▸ hX1.2.2.2.2
      rcases hL1 with ⟨L1, h1_prop, h1_pw, h1_cov⟩
      let Ls : List (VBox V) := L1.flatMap (fun X => vboxRefineWord X (vSeq k))
      refine ⟨Ls, ?_, ?_, ?_⟩
      · intro Y hY
        rcases List.mem_flatMap.mp hY with ⟨X, hXL1, hYref⟩
        have hXp := h1_prop X hXL1
        have hYp := (vboxRefineWord_spec X (vSeq k) hXp.2.2.2.1).1 Y hYref
        refine ⟨hXp.1.trans hYp.1, hYp.2.1 ▸ hXp.2.1, hYp.2.2.1 ▸ hXp.2.2.1, hYp.2.2.2.1,
          fun a ha hcl => ?_, hYp.2.2.2.2⟩
        apply hXp.2.2.2.2 a ha
        rw [VBox.toSec, secClosure_box] at hcl ⊢
        rcases hcl with ⟨s, hs, t, ht, rfl⟩
        exact ⟨s, (cyl_subset_iff_prefix.mpr hYp.1) hs, t,
          ⟨hYp.2.1 ▸ ht.1, hYp.2.2.1 ▸ ht.2⟩, rfl⟩
      · -- Pairwise disjointness of `flatMap` over pairwise disjoint lists!
        have hpw_flat : ∀ (M : List (VBox V)),
            (∀ X ∈ M, LambdaProp A B X.toSec) →
            (M.Pairwise fun X₁ X₂ => Disjoint (Cyl X₁.w) (Cyl X₂.w)) →
            (M.flatMap fun X => vboxRefineWord X (vSeq k)).Pairwise
              (fun Y₁ Y₂ => Disjoint (Cyl Y₁.w) (Cyl Y₂.w)) := by
          intro M
          induction M with
          | nil => intro _ _; exact List.Pairwise.nil
          | cons X M' ih =>
            intro hMlam hMpw
            rw [List.pairwise_cons] at hMpw
            simp only [List.flatMap_cons, List.pairwise_append]
            have hXspec := vboxRefineWord_spec X (vSeq k) (hMlam X (List.mem_cons_self ..))
            refine ⟨hXspec.2.1, ih (fun Z hZ => hMlam Z (List.mem_cons_of_mem _ hZ)) hMpw.2, ?_⟩
            intro Y₁ hY₁ Y₂ hY₂
            rcases List.mem_flatMap.mp hY₂ with ⟨X', hX'M', hY₂ref⟩
            have hX'spec := vboxRefineWord_spec X' (vSeq k)
              (hMlam X' (List.mem_cons_of_mem _ hX'M'))
            exact (hMpw.1 X' hX'M').mono
              (cyl_subset_iff_prefix.mpr (hXspec.1 Y₁ hY₁).1)
              (cyl_subset_iff_prefix.mpr (hX'spec.1 Y₂ hY₂ref).1)
        exact hpw_flat L1 (fun X hX => (h1_prop X hX).2.2.2.1) h1_pw
      · rw [h1_cov]
        ext s
        simp only [Set.mem_iUnion, Ls, List.mem_flatMap]
        constructor
        · rintro ⟨X, hXL1, hsX⟩
          have hpart := (vboxRefineWord_spec X (vSeq k) (h1_prop X hXL1).2.2.2.1).2.2
          rw [hpart] at hsX
          rcases Set.mem_iUnion₂.mp hsX with ⟨Y, hYref, hsY⟩
          exact ⟨Y, ⟨X, hXL1, hYref⟩, hsY⟩
        · rintro ⟨Y, ⟨X, hXL1, hYref⟩, hsY⟩
          have hpart := (vboxRefineWord_spec X (vSeq k) (h1_prop X hXL1).2.2.2.1).2.2
          exact ⟨X, hXL1, hpart ▸ Set.mem_iUnion₂.mpr ⟨Y, hYref, hsY⟩⟩
    classical
    let stepL (W : VBox V) : List (VBox V) :=
      if h : W ∈ Fn then Classical.choose (hboxStep W (hFn.2.1 W h)) else []
    have hstepL_spec (W : VBox V) (hW : W ∈ Fn) :=
      Classical.choose_spec (hboxStep W (hFn.2.1 W hW))
    let Fn' : Set (VBox V) := ⋃ W ∈ Fn, { X | X ∈ stepL W }
    have hcov_eq : (⋃ W' ∈ Fn', Cyl W'.w) = ⋃ W ∈ Fn, Cyl W.w := by
      ext s; simp only [Set.mem_iUnion, Fn']
      constructor
      · rintro ⟨W', ⟨W, hW, hW'L⟩, hsW'⟩
        simp only [stepL, hW, ↓reduceDIte] at hW'L
        exact ⟨W, hW, (hstepL_spec W hW).2.2 ▸ Set.mem_iUnion₂.mpr ⟨W', hW'L, hsW'⟩⟩
      · rintro ⟨W, hW, hsW⟩
        rw [(hstepL_spec W hW).2.2] at hsW
        rcases Set.mem_iUnion₂.mp hsW with ⟨W', hW'L, hsW'⟩
        exact ⟨W', ⟨W, hW, by simp only [stepL, hW, ↓reduceDIte]; exact hW'L⟩, hsW'⟩
    refine ⟨Fn', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · exact hFn.1.biUnion fun W _ => (stepL W).finite_toSet.countable
    · intro W' hW'
      rcases Set.mem_iUnion₂.mp hW' with ⟨W, hW, hW'L⟩
      simp only [stepL, hW, ↓reduceDIte] at hW'L
      exact ((hstepL_spec W hW).1 W' hW'L).2.2.2.1
    · intro X₁ hX₁ X₂ hX₂ hne
      rcases Set.mem_iUnion₂.mp hX₁ with ⟨W₁, hW₁, hL₁⟩
      rcases Set.mem_iUnion₂.mp hX₂ with ⟨W₂, hW₂, hL₂⟩
      simp only [stepL, hW₁, ↓reduceDIte] at hL₁
      simp only [stepL, hW₂, ↓reduceDIte] at hL₂
      by_cases hWeq : W₁ = W₂
      · subst hWeq
        have hpw := (hstepL_spec W₁ hW₁).2.1
        have hsymm : ∀ (L : List (VBox V)), L.Pairwise (fun a b => Disjoint (Cyl a.w) (Cyl b.w)) →
            ∀ a ∈ L, ∀ b ∈ L, a ≠ b → Disjoint (Cyl a.w) (Cyl b.w) := by
          intro L hL
          induction hL with
          | nil => intro _ ha; cases ha
          | cons hhd _ ih =>
            intro a ha b hb hab
            rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
            · exact (hab rfl).elim
            · exact hhd b hb'
            · exact (hhd a ha').symm
            · exact ih a ha' b hb' hab
        exact hsymm _ hpw X₁ hL₁ X₂ hL₂ hne
      · exact (hFn.2.2.1 W₁ hW₁ W₂ hW₂ hWeq).mono
          (cyl_subset_iff_prefix.mpr ((hstepL_spec W₁ hW₁).1 X₁ hL₁).1)
          (cyl_subset_iff_prefix.mpr ((hstepL_spec W₂ hW₂).1 X₂ hL₂).1)
    · rw [hcov_eq]; exact hFn.2.2.2.1
    · intro s hs; rw [hcov_eq] at hs; exact hFn.2.2.2.2 s hs
    · intro W' hW'
      rcases Set.mem_iUnion₂.mp hW' with ⟨W, hW, hW'L⟩
      simp only [stepL, hW, ↓reduceDIte] at hW'L
      have h := (hstepL_spec W hW).1 W' hW'L
      exact ⟨W, hW, h.1, h.2.1, h.2.2.1⟩
    · intro a ha W' hW'
      rcases Set.mem_iUnion₂.mp hW' with ⟨W, hW, hW'L⟩
      simp only [stepL, hW, ↓reduceDIte] at hW'L
      exact ((hstepL_spec W hW).1 W' hW'L).2.2.2.2.1 a ha
    · intro W' hW'
      rcases Set.mem_iUnion₂.mp hW' with ⟨W, hW, hW'L⟩
      simp only [stepL, hW, ↓reduceDIte] at hW'L
      exact ((hstepL_spec W hW).1 W' hW'L).2.2.2.2.2
  -- Helper: odd-to-even transition (`2k + 1 → 2k + 2`)
  have hOddStep (k : ℕ) (Fn : Set (VBox V)) (hFn : Inv (2 * k + 1) Fn) :
      ∃ Fn' : Set (VBox V),
        Inv (2 * k + 2) Fn' ∧
        (∀ W' ∈ Fn', ∃ W ∈ Fn, W.w <+: W'.w ∧ W.a' ≤ W'.a' ∧ W'.b' ≤ W.b') ∧
        (∀ W ∈ Fn, ∃ (pW : BH) (P : ℕ → VBox V),
          pW ∈ B ∧ ∀ i : ℕ, P i ∈ Fn' ∧ W.w <+: (P i).w ∧
            secClosure (P i).toSec ⊆ Metric.ball pW (1 / ((i : ℝ) + 1))) := by
    classical
    have hexSplit (W : VBox V) (hW : W ∈ Fn) := vbox_split_odd W (hFn.2.1 W hW) h2
    let pW_of (W : VBox V) (hW : W ∈ Fn) : BH := Classical.choose (hexSplit W hW)
    let h1 (W : VBox V) (hW : W ∈ Fn) := Classical.choose_spec (hexSplit W hW)
    let sW_of (W : VBox V) (hW : W ∈ Fn) : CantorSeq := Classical.choose (h1 W hW)
    let h2' (W : VBox V) (hW : W ∈ Fn) := Classical.choose_spec (h1 W hW)
    let Gs_of (W : VBox V) : Set (VBox V) :=
      if hW : W ∈ Fn then Classical.choose (h2' W hW) else ∅
    let P_of (W : VBox V) (hW : W ∈ Fn) : ℕ → VBox V :=
      Classical.choose (Classical.choose_spec (h2' W hW))
    have hGs_spec (W : VBox V) (hW : W ∈ Fn) :=
      Classical.choose_spec (Classical.choose_spec (h2' W hW))
    let Fn' : Set (VBox V) := ⋃ W ∈ Fn, Gs_of W
    have hcov_eq : (⋃ W' ∈ Fn', Cyl W'.w) = (⋃ W ∈ Fn, Cyl W.w) \
        { s : CantorSeq | ∃ W, ∃ hW : W ∈ Fn, s = sW_of W hW } := by
      ext s
      simp only [Set.mem_iUnion, Set.mem_sdiff, Set.mem_ofPred_eq, Fn']
      constructor
      · rintro ⟨W', ⟨W, hW, hW'G⟩, hsW'⟩
        simp only [Gs_of, hW, ↓reduceDIte] at hW'G
        have hpart := (hGs_spec W hW).2.2.2.2.2.1
        have hsin : s ∈ Cyl W.w \ {sW_of W hW} := hpart ▸ Set.mem_iUnion₂.mpr ⟨W', hW'G, hsW'⟩
        refine ⟨⟨W, hW, hsin.1⟩, ?_⟩
        rintro ⟨W₂, hW₂, rfl⟩
        by_cases hWeq : W = W₂
        · subst hWeq; exact hsin.2 rfl
        · have hsW₂_in : sW_of W₂ hW₂ ∈ Cyl W₂.w := by
            have hpW₂ := (Set.ext_iff.mp
              (secSet_box V W₂.w W₂.a' W₂.b' W₂.ha' W₂.hab' W₂.hb') (pW_of W₂ hW₂)).mp
              (hGs_spec W₂ hW₂).1.1
            have hfib := (hGs_spec W₂ hW₂).2.1
            rcases hpW₂ with ⟨s', hs', t', _, heq1⟩
            rcases hfib with ⟨t'', _, heq2⟩
            have hseq : s' = sW_of W₂ hW₂ := (secPt_injective V (heq1.symm.trans heq2)).1
            exact hseq ▸ hs'
          exact Set.disjoint_left.mp (hFn.2.2.1 W hW W₂ hW₂ hWeq) hsin.1 hsW₂_in
      · rintro ⟨⟨W, hW, hsW⟩, hnot⟩
        have hsne : s ≠ sW_of W hW := fun heq => hnot ⟨W, hW, heq⟩
        have hpart := (hGs_spec W hW).2.2.2.2.2.1
        have hmem : s ∈ ⋃ X ∈ Classical.choose (h2' W hW), Cyl X.w := hpart.symm ▸ ⟨hsW, hsne⟩
        rcases Set.mem_iUnion₂.mp hmem with ⟨W', hW'G, hsW'⟩
        exact ⟨W', ⟨W, hW, by simp only [Gs_of, hW, ↓reduceDIte]; exact hW'G⟩, hsW'⟩
    have homit_count : { s : CantorSeq | ∃ W, ∃ hW : W ∈ Fn, s = sW_of W hW }.Countable := by
      have hsub : { s : CantorSeq | ∃ W, ∃ hW : W ∈ Fn, s = sW_of W hW } ⊆
          (fun W : Fn => sW_of W.1 W.2) '' Set.univ := by
        rintro s ⟨W, hW, rfl⟩; exact ⟨⟨W, hW⟩, trivial, rfl⟩
      have : Countable Fn := Set.countable_coe_iff.mpr hFn.1
      exact (Set.countable_univ.image _).mono hsub
    refine ⟨Fn', ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · refine hFn.1.biUnion fun W hW => ?_
      simp only [Gs_of, hW, ↓reduceDIte]
      exact (hGs_spec W hW).2.2.1
    · intro W' hW'
      rcases Set.mem_iUnion₂.mp hW' with ⟨W, hW, hW'G⟩
      simp only [Gs_of, hW, ↓reduceDIte] at hW'G
      exact ((hGs_spec W hW).2.2.2.1 W' hW'G).2.2.2
    · intro X₁ hX₁ X₂ hX₂ hne
      rcases Set.mem_iUnion₂.mp hX₁ with ⟨W₁, hW₁, hG₁⟩
      rcases Set.mem_iUnion₂.mp hX₂ with ⟨W₂, hW₂, hG₂⟩
      simp only [Gs_of, hW₁, ↓reduceDIte] at hG₁
      simp only [Gs_of, hW₂, ↓reduceDIte] at hG₂
      by_cases hWeq : W₁ = W₂
      · subst hWeq
        exact (hGs_spec W₁ hW₁).2.2.2.2.1 X₁ hG₁ X₂ hG₂ hne
      · exact (hFn.2.2.1 W₁ hW₁ W₂ hW₂ hWeq).mono
          (cyl_subset_iff_prefix.mpr ((hGs_spec W₁ hW₁).2.2.2.1 X₁ hG₁).1)
          (cyl_subset_iff_prefix.mpr ((hGs_spec W₂ hW₂).2.2.2.1 X₂ hG₂).1)
    · rw [hcov_eq]
      have hcompl : ((⋃ W ∈ Fn, Cyl W.w) \ { s | ∃ W, ∃ hW : W ∈ Fn, s = sW_of W hW })ᶜ =
          (⋃ W ∈ Fn, Cyl W.w)ᶜ ∪ { s | ∃ W, ∃ hW : W ∈ Fn, s = sW_of W hW } := by
        ext s; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]; tauto
      rw [hcompl]
      exact hFn.2.2.2.1.union homit_count
    · intro s hs
      rw [hcov_eq] at hs
      by_cases hsFn : s ∈ ⋃ W ∈ Fn, Cyl W.w
      · have hmem : s ∈ { s' | ∃ W, ∃ hW : W ∈ Fn, s' = sW_of W hW } := by
          by_contra hnot; exact hs ⟨hsFn, hnot⟩
        rcases hmem with ⟨W, hW, rfl⟩
        exact ⟨pW_of W hW, (hGs_spec W hW).2.1, (hGs_spec W hW).1.2⟩
      · exact hFn.2.2.2.2 s hsFn
    · intro W' hW'
      rcases Set.mem_iUnion₂.mp hW' with ⟨W, hW, hW'G⟩
      simp only [Gs_of, hW, ↓reduceDIte] at hW'G
      have h := (hGs_spec W hW).2.2.2.1 W' hW'G
      exact ⟨W, hW, h.1, h.2.1, h.2.2.1⟩
    · intro W hW
      refine ⟨pW_of W hW, P_of W hW, (hGs_spec W hW).1.2, fun i => ?_⟩
      have hPi := (hGs_spec W hW).2.2.2.2.2.2 i
      refine ⟨Set.mem_iUnion₂.mpr ⟨W, hW, by simp only [Gs_of, hW, ↓reduceDIte]; exact hPi.1⟩,
        ((hGs_spec W hW).2.2.2.1 _ hPi.1).1, hPi.2⟩
  -- Build the sequence `Fseq : ℕ → { Fn : Set (VBox V) // Inv n Fn }` by `Nat.rec`!
  let F0 : Set (VBox V) := {VBox.full V}
  have hF0_inv : Inv 0 F0 := by
    refine ⟨Set.countable_singleton _, ?_, ?_, ?_, ?_⟩
    · intro W hW; simp only [F0, Set.mem_singleton_iff] at hW; subst hW
      rwa [VBox.full_toSec]
    · intro W₁ h₁ W₂ h₂ hne
      simp only [F0, Set.mem_singleton_iff] at h₁ h₂; subst h₁; subst h₂; exact (hne rfl).elim
    · have : (⋃ W ∈ F0, Cyl W.w) = Set.univ := by ext s; simp [F0, VBox.full]
      rw [this, Set.compl_univ]; exact Set.countable_empty
    · intro s hs
      have : (⋃ W ∈ F0, Cyl W.w) = Set.univ := by ext x; simp [F0, VBox.full]
      rw [this] at hs; exact (hs (Set.mem_univ s)).elim
  -- Package step transitions cleanly by parity of `n`:
  let nextF : ∀ (n : ℕ), { Fn : Set (VBox V) // Inv n Fn } → { Fn' : Set (VBox V) // Inv (n + 1) Fn' } :=
    fun n prev =>
      if h : n % 2 = 0 then
        have hEq : n = 2 * (n / 2) := by omega
        let hprev : Inv (2 * (n / 2)) prev.1 := hEq ▸ prev.2
        let hex := hEvenStep (n / 2) prev.1 hprev
        ⟨Classical.choose hex, by
          have h1 := (Classical.choose_spec hex).1
          rwa [show 2 * (n / 2) + 1 = n + 1 by omega] at h1⟩
      else
        have hEq : n = 2 * (n / 2) + 1 := by omega
        let hprev : Inv (2 * (n / 2) + 1) prev.1 := hEq ▸ prev.2
        let hex := hOddStep (n / 2) prev.1 hprev
        ⟨Classical.choose hex, by
          have h1 := (Classical.choose_spec hex).1
          rwa [show 2 * (n / 2) + 2 = n + 1 by omega] at h1⟩
  let Fseq : ∀ n : ℕ, { Fn : Set (VBox V) // Inv n Fn } :=
    Nat.rec ⟨F0, hF0_inv⟩ nextF
  let F : ℕ → Set (VBox V) := fun n => (Fseq n).1
  have hFinv (n : ℕ) : Inv n (F n) := (Fseq n).2
  -- Extract step properties cleanly!
  have hF_parent (n : ℕ) : ∀ W' ∈ F (n + 1), ∃ W ∈ F n, W.w <+: W'.w ∧ W.a' ≤ W'.a' ∧ W'.b' ≤ W.b' := by
    intro W' hW'
    change W' ∈ (nextF n (Fseq n)).1 at hW'
    dsimp only [nextF] at hW'
    split_ifs at hW' with h
    · have hprev : Inv (2 * (n / 2)) (Fseq n).1 :=
        (show n = 2 * (n / 2) by omega) ▸ (Fseq n).2
      exact (Classical.choose_spec (hEvenStep (n / 2) (Fseq n).1 hprev)).2.1 W' hW'
    · have hprev : Inv (2 * (n / 2) + 1) (Fseq n).1 :=
        (show n = 2 * (n / 2) + 1 by omega) ▸ (Fseq n).2
      exact (Classical.choose_spec (hOddStep (n / 2) (Fseq n).1 hprev)).2.1 W' hW'
  have hF_anc {n m : ℕ} (hnm : n ≤ m) :
      ∀ W' ∈ F m, ∃ W ∈ F n, W.w <+: W'.w ∧ W.a' ≤ W'.a' ∧ W'.b' ≤ W.b' := by
    induction m, hnm using Nat.le_induction with
    | base => intro W' hW'; exact ⟨W', hW', List.prefix_refl _, le_rfl, le_rfl⟩
    | succ m hnm ih =>
      intro W' hW'
      rcases hF_parent m W' hW' with ⟨Wm, hWm, hpre1, ha1, hb1⟩
      rcases ih Wm hWm with ⟨Wn, hWn, hpre2, ha2, hb2⟩
      exact ⟨Wn, hWn, hpre2.trans hpre1, ha2.trans ha1, hb1.trans hb2⟩
  have hF_avoidA (k : ℕ) (a : BH) (ha : aSeq k = some a) :
      ∀ W' ∈ F (2 * k + 1), a ∉ secClosure W'.toSec := by
    intro W' hW'
    change W' ∈ (nextF (2 * k) (Fseq (2 * k))).1 at hW'
    dsimp only [nextF] at hW'
    have hpar : (2 * k) % 2 = 0 := by omega
    simp only [hpar, ↓reduceDIte] at hW'
    have hprev : Inv (2 * ((2 * k) / 2)) (Fseq (2 * k)).1 :=
      (show 2 * k = 2 * ((2 * k) / 2) by omega) ▸ (Fseq (2 * k)).2
    have hspec := (Classical.choose_spec (hEvenStep ((2 * k) / 2) (Fseq (2 * k)).1 hprev)).2.2.1
    exact hspec a (by rwa [show (2 * k) / 2 = k by omega]) W' hW'
  have hF_refV (k : ℕ) :
      ∀ W' ∈ F (2 * k + 1), Disjoint (Cyl W'.w) (Cyl (vSeq k)) ∨ vSeq k <+: W'.w := by
    intro W' hW'
    change W' ∈ (nextF (2 * k) (Fseq (2 * k))).1 at hW'
    dsimp only [nextF] at hW'
    have hpar : (2 * k) % 2 = 0 := by omega
    simp only [hpar, ↓reduceDIte] at hW'
    have hprev : Inv (2 * ((2 * k) / 2)) (Fseq (2 * k)).1 :=
      (show 2 * k = 2 * ((2 * k) / 2) by omega) ▸ (Fseq (2 * k)).2
    have hspec := (Classical.choose_spec (hEvenStep ((2 * k) / 2) (Fseq (2 * k)).1 hprev)).2.2.2 W' hW'
    rwa [show (2 * k) / 2 = k by omega] at hspec
  have hF_oddP (k : ℕ) :
      ∀ W ∈ F (2 * k + 1), ∃ (pW : BH) (P : ℕ → VBox V),
        pW ∈ B ∧ ∀ i : ℕ, P i ∈ F (2 * k + 2) ∧ W.w <+: (P i).w ∧
          secClosure (P i).toSec ⊆ Metric.ball pW (1 / ((i : ℝ) + 1)) := by
    intro W hW
    have hpar : (2 * k + 1) % 2 ≠ 0 := by omega
    have hprev : Inv (2 * ((2 * k + 1) / 2) + 1) (Fseq (2 * k + 1)).1 :=
      (show 2 * k + 1 = 2 * ((2 * k + 1) / 2) + 1 by omega) ▸ (Fseq (2 * k + 1)).2
    have hspec := (Classical.choose_spec (hOddStep ((2 * k + 1) / 2) (Fseq (2 * k + 1)).1 hprev)).2.2
    have hFnext : F (2 * k + 2) = Classical.choose (hOddStep ((2 * k + 1) / 2) (Fseq (2 * k + 1)).1 hprev) := by
      change (nextF (2 * k + 1) (Fseq (2 * k + 1))).1 = _
      dsimp only [nextF]
      simp only [hpar, ↓reduceDIte]
    rw [hFnext]
    exact hspec W hW
  -- Step 3: Define the one-line open set `D` and separating set `T = closure D \ D`!
  let halfBox (W : VBox V) : Set BH :=
    { p | ∃ s ∈ Cyl W.w, ∃ t : ℝ, ∃ ht : t ∈ Set.Ico (V.a : ℝ) (W.a' : ℝ),
      p = secPt V s t ⟨ht.1, le_trans ht.2.le (by exact_mod_cast (W.hab'.le.trans W.hb'))⟩ }
  let D : Set BH := sideLeft V ∪ ⋃ n : ℕ, ⋃ W ∈ F n, halfBox W
  let T : Set BH := closure D \ D
  have hDopen : IsOpen D := by
    have hDeq : D = ⋃ n : ℕ, ⋃ W ∈ F n, (sideLeft V ∪ halfBox W) := by
      ext p
      simp only [D, Set.mem_union, Set.mem_iUnion]
      constructor
      · rintro (hL | ⟨n, W, hW, hpH⟩)
        · exact ⟨0, VBox.full V, Set.mem_singleton _, Or.inl hL⟩
        · exact ⟨n, W, hW, Or.inr hpH⟩
      · rintro ⟨n, W, hW, hL | hpH⟩
        · exact Or.inl hL
        · exact Or.inr ⟨n, W, hW, hpH⟩
    rw [hDeq]
    refine isOpen_iUnion fun n => isOpen_iUnion fun W => isOpen_iUnion fun _ => ?_
    exact isOpen_sideLeft_union_halfBox V W.w W.a' W.ha' (W.hab'.le.trans W.hb')
  have hDdisjR : Disjoint D (sideRight V) := by
    rw [Set.disjoint_left]
    intro p hpD hpR
    rcases hpD with hpL | hpH
    · exact Set.disjoint_left.mp (disjoint_sideLeft_sideRight V) hpL hpR
    · rcases Set.mem_iUnion.mp hpH with ⟨n, hpH'⟩
      rcases Set.mem_iUnion₂.mp hpH' with ⟨W, _, s, _, t, ht, rfl⟩
      have hcl : secPt V s t _ ∈ secClosure V := ⟨s, t, ⟨ht.1, le_trans ht.2.le (by exact_mod_cast (W.hab'.le.trans W.hb'))⟩, rfl⟩
      exact ((Set.ext_iff.mp (sideLeft_union_sideRight V) _).mp (Or.inr hpR)) hcl
  have hTsep : IsSeparating T := by
    refine ⟨isClosed_closure.inter hDopen.isClosed_compl, D, (closure D)ᶜ, hDopen,
      isClosed_closure.isOpen_compl,
      (sideLeft_nonempty V).mono Set.subset_union_left, ?_, ?_, ?_⟩
    · refine (sideRight_nonempty V).mono fun x hxR hxCl => ?_
      exact Set.disjoint_left.mp (hDdisjR.closure_left (isOpen_sideRight V)) hxCl hxR
    · rw [Set.disjoint_left]; intro x hxD hxC; exact hxC (subset_closure hxD)
    · ext x; simp only [T, Set.mem_compl_iff, Set.mem_sdiff, Set.mem_union]; tauto
  have hTsubCl : T ⊆ secClosure V := by
    intro p hpT
    by_contra hpNot
    rcases (Set.ext_iff.mp (sideLeft_union_sideRight V) p).mpr hpNot with hpL | hpR
    · exact hpT.2 (Or.inl hpL)
    · exact Set.disjoint_left.mp (hDdisjR.closure_left (isOpen_sideRight V)) hpT.1 hpR
  -- Step 4: KEY LOCALIZATION LEMMA: `p = secPt V s t ∈ T` with `s ∈ Cyl W.w (W ∈ F n)` ⇒ `p ∈ secClosure W.toSec`!
  have hLoc (n : ℕ) (W : VBox V) (hW : W ∈ F n) (s : CantorSeq) (hs : s ∈ Cyl W.w)
      (t : ℝ) (ht : t ∈ Set.Icc (V.a : ℝ) (V.b : ℝ)) (hpT : secPt V s t ht ∈ T) :
      secPt V s t ht ∈ secClosure W.toSec := by
    rw [VBox.toSec, secClosure_box]
    refine ⟨s, hs, t, ⟨?_, ?_⟩, rfl⟩
    · -- `W.a' ≤ t`: if `t < W.a'`, then `secPt V s t ht ∈ halfBox W ⊆ D`, contradicting `hpT.2`!
      by_contra hlt; push Not at hlt
      exact hpT.2 (Or.inr (Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion₂.mpr ⟨W, hW, s, hs, t, ⟨ht.1, hlt⟩, rfl⟩⟩))
    · -- `t ≤ W.b'`: if `W.b' < t`, `rightOpenBox V W.w W.b'` is an open nbhd disjoint from `D`!
      by_contra hgt; push Not at hgt
      let O := secSet (rightOpenBox V W.w W.b' (W.ha'.trans W.hab'.le) W.hb')
      have hOopen : IsOpen O := isOpen_secSet _
      have hpO : secPt V s t ht ∈ O := by
        unfold O rightOpenBox; rw [secSet_strip]
        refine ⟨s, hs, t, ⟨hgt, ?_⟩, rfl⟩
        push_cast; linarith [ht.2, V.hb_real]
      rcases mem_closure_iff.mp hpT.1 O hOopen hpO with ⟨q, hqO, hqD⟩
      unfold O rightOpenBox at hqO; rw [secSet_strip] at hqO
      rcases hqO with ⟨sq, hsqW, tq, htq, rfl⟩
      rcases hqD with hqL | hqH
      · rw [sideLeft_eq_preimage, Set.mem_preimage] at hqL
        have hpos : 0 < py (upperArch sq tq) := (py_upperArch_pos_iff sq tq).mpr
          ⟨lt_trans (lt_of_lt_of_le V.ha_real (by exact_mod_cast (W.ha'.trans W.hab'.le))) htq.1,
           lt_trans htq.2 (by push_cast; linarith [V.hb_real])⟩
        have hta : (V.a : ℝ) < tq := lt_of_le_of_lt (by exact_mod_cast (W.ha'.trans W.hab'.le)) htq.1
        rcases hqL with ⟨_, hlt'⟩ | ⟨hy, _⟩
        · simp [secPt, uPt, recoverUpperT_upperArch] at hlt'; linarith
        · simp [secPt, uPt] at hy; linarith
      · rcases Set.mem_iUnion.mp hqH with ⟨m, hqH'⟩
        rcases Set.mem_iUnion₂.mp hqH' with ⟨Z, hZ, sz, hszZ, tz, htz, heq⟩
        have h1 := congrArg (fun x : BH => ((Phi^[V.k]) x).1) heq
        have h2 : upperArch sq tq = upperArch sz tz := by simpa [secPt, uPt] using h1
        rcases upperArch_injective h2 with ⟨rfl, rfl⟩
        -- Compare `n` and `m`: in BOTH cases `Z.a' ≤ W.b' < tq`, contradicting `tq < Z.a'`!
        rcases le_total n m with hnm | hmn
        · rcases hF_anc hnm Z hZ with ⟨W', hW', hpre, _, hZb⟩
          have hWeq : W' = W := by
            by_contra hne
            exact Set.disjoint_left.mp ((hFinv n).2.2.1 W' hW' W hW hne)
              ((cyl_subset_iff_prefix.mpr hpre) hszZ) hsqW
          rw [hWeq] at hZb
          have hltZW : (Z.a' : ℝ) < (W.b' : ℝ) := by exact_mod_cast (lt_of_lt_of_le Z.hab' hZb)
          have htq1 : (W.b' : ℝ) < tq := htq.1
          linarith [htq1, htz.2]
        · rcases hF_anc hmn W hW with ⟨Z', hZ', hpre, hZa, _⟩
          have hZeq : Z' = Z := by
            by_contra hne
            exact Set.disjoint_left.mp ((hFinv m).2.2.1 Z' hZ' Z hZ hne)
              ((cyl_subset_iff_prefix.mpr hpre) hsqW) hszZ
          rw [hZeq] at hZa
          have hltZW : (Z.a' : ℝ) < (W.b' : ℝ) := by exact_mod_cast (lt_of_le_of_lt hZa W.hab')
          have htq1 : (W.b' : ℝ) < tq := htq.1
          linarith [htq1, htz.2]
  -- Step 5: `Disjoint T A`!
  have hTdisjA : Disjoint T A := by
    rw [Set.disjoint_left]
    intro a haT haA
    rcases haSeq_surj a haA with ⟨k, hk⟩
    rcases hTsubCl haT with ⟨sa, ta, hta, haEq⟩
    -- `sa` MUST lie in `⋃ W ∈ F (2 * k + 1), Cyl W.w` because omitted strands meet `B`!
    have hsaIn : sa ∈ ⋃ W ∈ F (2 * k + 1), Cyl W.w := by
      by_contra hnot
      rcases (hFinv (2 * k + 1)).2.2.2.2 sa hnot with ⟨b, hbFib, hbB⟩
      have hba : b ∈ composant a := by
        have hmem : a ∈ secFiberClosure V sa := ⟨ta, hta, haEq⟩
        exact secFiberClosure_subset_composant_of_inter ⟨a, hmem, mem_composant_self a⟩ hbFib
      exact hnoComp a haA b hbB hba
    rcases Set.mem_iUnion₂.mp hsaIn with ⟨W, hW, hsaW⟩
    have haCl : a ∈ secClosure W.toSec := haEq ▸ hLoc (2 * k + 1) W hW sa hsaW ta hta (haEq ▸ haT)
    exact hF_avoidA k a hk W hW haCl
  -- Step 6: `∀ S, IsSeparating S → Disjoint S B → IsGAvoidable S T` via widened `Vplus` + Lemma 2!
  refine ⟨T, hTsep, hTdisjA, ?_⟩
  intro S hS hSB
  let Vplus : Sec := ⟨V.k, V.a / 2, (V.b + 1) / 2,
    by linarith [V.ha], by linarith [V.ha, V.hab, V.hb], by linarith [V.hb]⟩
  have hTVplus : T ⊆ secSet Vplus := by
    intro p hpT
    rcases hTsubCl hpT with ⟨s, t, ht, rfl⟩
    refine ⟨s, t, ⟨by dsimp only [Vplus]; push_cast; linarith [V.ha_real, ht.1],
      by dsimp only [Vplus]; push_cast; linarith [V.hb_real, ht.2]⟩, rfl⟩
  refine rudin_lemma_2 hS.1 Vplus hTVplus ?_
  intro v
  have hv_mem : v ∈ Set.range vSeq := by rw [← hvSeq]; exact Set.mem_univ v
  rcases hv_mem with ⟨k, hk⟩
  -- Find `W ∈ F (2 * k + 1)` with `v <+: W.w`!
  have hexW : ∃ W ∈ F (2 * k + 1), v <+: W.w := by
    have hunc := cyl_not_countable v
    have hex_s : ∃ s ∈ Cyl v, s ∈ ⋃ W ∈ F (2 * k + 1), Cyl W.w := by
      by_contra hall; push Not at hall
      exact hunc ((hFinv (2 * k + 1)).2.2.2.1.mono fun s hs => hall s hs)
    rcases hex_s with ⟨s, hsv, hsF⟩
    rcases Set.mem_iUnion₂.mp hsF with ⟨W, hW, hsW⟩
    refine ⟨W, hW, ?_⟩
    rcases hF_refV k W hW with hdisj | hpre
    · rw [hk] at hdisj
      exact (Set.disjoint_left.mp hdisj hsW hsv).elim
    · rwa [hk] at hpre
  rcases hexW with ⟨W, hW, hvpreW⟩
  rcases hF_oddP k W hW with ⟨pW, P, hpWB, hPspec⟩
  have hpW_notS : pW ∉ S := fun h => Set.disjoint_left.mp hSB h hpWB
  rcases Metric.isOpen_iff.mp hS.1.isOpen_compl pW hpW_notS with ⟨ε, hε, hball⟩
  obtain ⟨i, hi⟩ := exists_nat_one_div_lt hε
  have hPi_mem : P i ∈ F (2 * k + 2) := (hPspec i).1
  have hvpreP : v <+: (P i).w := hvpreW.trans (hPspec i).2.1
  have hPi_compl : secClosure (P i).toSec ⊆ Sᶜ :=
    (hPspec i).2.2.trans ((Metric.ball_subset_ball hi.le).trans hball)
  rcases exists_stripConcatWord_of_prefix hvpreP with ⟨u, hu⟩
  refine ⟨u, ?_⟩
  rw [Sec.strip_strip_eq, hu, Set.disjoint_left]
  rintro q hqStrip ⟨hqT, hqS⟩
  rw [secSet_strip] at hqStrip
  rcases hqStrip with ⟨sq, hsqP, tq, _, rfl⟩
  rcases hTsubCl hqT with ⟨sq', tq', htq', heq⟩
  have h1 := congrArg (fun x : BH => ((Phi^[V.k]) x).1) heq
  have h2 : upperArch sq tq = upperArch sq' tq' := by simpa [Vplus, secPt, uPt] using h1
  rcases upperArch_injective h2 with ⟨rfl, rfl⟩
  have hqCl : secPt V sq tq htq' ∈ secClosure (P i).toSec :=
    hLoc (2 * k + 2) (P i) hPi_mem sq hsqP tq htq' (heq ▸ hqT)
  exact hPi_compl hqCl (heq ▸ hqS)

end Erdos910
