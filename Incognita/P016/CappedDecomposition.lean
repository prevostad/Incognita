/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.P016.OptimalIndex
public import Incognita.P016.PullConsequences
public import Incognita.P016.TypicalSamples

/-! # P016: the cost of the bad rounds of Capped-Transfer

A round `u` is *bad* when the samples are not typical (`𝒢_u` fails) or the index of an optimal arm
is low (`𝓛_u` holds) [INC-P016, Appendix sec:proof-tight]. The proofs of Theorem `thm:tight` and of
Proposition `prop:price`(ii) bound the pulls of a suboptimal arm by a deterministic number, plus the
number of rounds `t` that follow a bad round `u ≤ t ≤ m u` closely, plus a count that depends on the
stacks only.

* `card_filter_exists_bad_le`: on one path, the number of these rounds `t` is at most
  `2 m (∑_u u 𝟙(𝒢_u fails) + ∑_j 2^j 𝟙(𝓛_u holds for some u of the block j))`.
* `exists_forall_lintegral_onlineCount_le`: the expectation of this weighted sum is at most a
  constant that depends on `K` and on the schedule only, by Lemmas `lem:cap-event` and `lem:opt`.
  This is Step 1 (`m = 1`) and Step 4 (`m = 2K`) of the proof of Theorem `thm:tight`: the paper sums
  the probabilities of (eq:late) over `t`, here the sums are exchanged on each path.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Learning Finset Bandits.ArrayModel Incognita.TransferBandits

open scoped ENNReal

namespace Incognita.P016

open Classical in
/-- The rounds `t < T` that follow closely, `u ≤ t ≤ m u`, a round `u ≥ t₀` where `Q` or `R` holds,
are at most `2 m` times the sum of the `u` where `Q` holds and of the lengths `2^j` of the blocks
`2^j ≤ u < 2^{j+1}` that contain a round where `R` holds (`R' j`). -/
lemma card_filter_exists_bad_le {m t₀ j₀ T : ℕ} (hm : 1 ≤ m) (ht₀ : 2 ^ j₀ ≤ t₀)
    {Q R R' : ℕ → Prop}
    (hR : ∀ j u, t₀ ≤ u → u < T → 2 ^ j ≤ u → u < 2 ^ (j + 1) → R u → R' j) :
    (#{t ∈ range T | ∃ u, t₀ ≤ u ∧ u ≤ t ∧ t ≤ m * u ∧ (Q u ∨ R u)} : ℝ≥0∞) ≤
      2 * m * (∑ u ∈ Ico t₀ T, (if Q u then (u : ℝ≥0∞) else 0) +
        ∑ j ∈ Ico j₀ T, if R' j then (2 : ℝ≥0∞) ^ j else 0) := by
  have h : #{t ∈ range T | ∃ u, t₀ ≤ u ∧ u ≤ t ∧ t ≤ m * u ∧ (Q u ∨ R u)} ≤
      2 * m * (∑ u ∈ Ico t₀ T, (if Q u then u else 0) +
        ∑ j ∈ Ico j₀ T, if R' j then 2 ^ j else 0) := by
    have hsub : {t ∈ range T | ∃ u, t₀ ≤ u ∧ u ≤ t ∧ t ≤ m * u ∧ (Q u ∨ R u)} ⊆
        ({u ∈ Ico t₀ T | Q u}.biUnion fun u ↦ Icc u (m * u)) ∪
          {j ∈ Ico j₀ T | R' j}.biUnion fun j ↦ Ico (2 ^ j) (m * 2 ^ (j + 1)) := by
      intro t ht
      obtain ⟨htT, u, hu0, hut, htu, hu⟩ := mem_filter.1 ht
      have huT : u < T := hut.trans_lt (mem_range.1 htT)
      rcases hu with hu | hu
      · exact mem_union_left _ (mem_biUnion.2 ⟨u, mem_filter.2 ⟨mem_Ico.2 ⟨hu0, huT⟩, hu⟩,
          mem_Icc.2 ⟨hut, htu⟩⟩)
      · have hu1 : u ≠ 0 := (Nat.two_pow_pos j₀ |>.trans_le (ht₀.trans hu0)).ne'
        have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 hu1
        have h2 : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self one_lt_two u
        have h3 : j₀ ≤ Nat.log 2 u := Nat.le_log_of_pow_le one_lt_two (ht₀.trans hu0)
        have h4 : Nat.log 2 u < T := (Nat.lt_two_pow_self.trans_le h1).trans huT
        refine mem_union_right _ (mem_biUnion.2 ⟨Nat.log 2 u,
          mem_filter.2 ⟨mem_Ico.2 ⟨h3, h4⟩, hR _ u hu0 huT h1 h2 hu⟩,
          mem_Ico.2 ⟨h1.trans hut, htu.trans_lt ?_⟩⟩)
        exact Nat.mul_lt_mul_of_pos_left h2 hm
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    rw [mul_add, ← sum_filter, ← sum_filter, mul_sum, mul_sum]
    refine add_le_add (card_biUnion_le.trans (sum_le_sum fun u hu ↦ ?_))
      (card_biUnion_le.trans (sum_le_sum fun j _ ↦ ?_))
    · have hu1 : 1 ≤ u := (Nat.one_le_two_pow.trans ht₀).trans (mem_Ico.1 (mem_filter.1 hu).1).1
      rw [Nat.card_Icc]
      have : 1 ≤ m * u := Nat.mul_pos hm hu1
      have h2 : 2 * m * u = m * u + m * u := by ring
      omega
    · rw [Nat.card_Ico, pow_succ]
      exact (Nat.sub_le _ _).trans_eq (by ring)
  refine (Nat.cast_le.2 h).trans_eq ?_
  push_cast
  rfl

/-- The first `t` rounds of the first `T` rounds, in the array model. -/
lemma take_histPairs_hist {α : Type*} [DecidableEq α] [Nonempty α] [MeasurableSpace α]
    [StandardBorelSpace α] (alg : Algorithm Unit α ℝ) (ω : ProbSpace α ℝ) {t T : ℕ} (ht : t ≤ T) :
    Fin.take t ht (histPairs (hist alg ω T)) = histPairs (hist alg ω t) := by
  rw [hist_eq_history, hist_eq_history]
  rfl

section Expectation

variable {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α]

omit [Nonempty α] in
/-- The event that the index of an optimal arm is low at some round `t ≥ K` of the block `j` is
measurable, on the seed and the game. -/
lemma measurableSet_exists_hasLowOptimalIndex (𝓕 : Set (ℝ → ℝ)) (L : α → ℝ) (S : CappedSchedule)
    (ν : Kernel α ℝ) (T j : ℕ) :
    MeasurableSet {p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) | ∃ (t : ℕ) (ht : t ≤ T),
      2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t ∧
        HasLowOptimalIndex 𝓕 L S ν p.1 t (p.2.1, Fin.take t ht p.2.2)} := by
  have h : {p : RoundingSeed α × (Source α × (Fin T → α × ℝ)) | ∃ (t : ℕ) (ht : t ≤ T),
      2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t ∧
        HasLowOptimalIndex 𝓕 L S ν p.1 t (p.2.1, Fin.take t ht p.2.2)} =
      ⋃ (t : ℕ) (ht : t ≤ T) (_ : 2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t) (i : α)
        (_ : (ν i)[id] = bestMean ν), {p | gridIndex 𝓕 (fun k ↦ L k + S.width t) S.grid
          (cappedRate S.bonus S.grid) p.1 t (p.2.1, Fin.take t ht p.2.2) i <
            ((bestMean ν - S.width t : ℝ) : EReal)} := by
    ext p
    simp only [HasLowOptimalIndex, cappedIndex, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop,
      and_assoc]
  rw [h]
  exact .iUnion fun t ↦ .iUnion fun ht ↦ .iUnion fun _ ↦ .iUnion fun i ↦ .iUnion fun _ ↦
    P013.measurableSet_gridIndex_lt ht i _

/-- The weighted sums of the bounds of Lemmas `lem:cap-event` and `lem:opt` are at most a constant
that depends on `K` only. -/
lemma sum_bad_bounds_le (K : ℝ) (hK : 0 ≤ K) (t₀ j₀ T : ℕ) :
    ∑ u ∈ Ico t₀ T, (u : ℝ≥0∞) * ENNReal.ofReal (3 * K / (u : ℝ) ^ 3) +
        ∑ j ∈ Ico j₀ T, (2 : ℝ≥0∞) ^ j * ENNReal.ofReal (K / (2 ^ j * (j * Real.log 2) ^ 2)) ≤
      ENNReal.ofReal ((3 * K + K / Real.log 2 ^ 2) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := by
  have hs : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ 2 := Real.summable_one_div_nat_pow.2 one_lt_two
  have key (c : ℝ) (hc : 0 ≤ c) (s : Finset ℕ) :
      ∑ n ∈ s, ENNReal.ofReal (c * (1 / (n : ℝ) ^ 2)) ≤
        ENNReal.ofReal (c * ∑' n : ℕ, 1 / (n : ℝ) ^ 2) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity, ← mul_sum]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hs.sum_le_tsum s fun _ _ ↦ by positivity) hc)
  have h0 : 0 ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := tsum_nonneg fun _ ↦ by positivity
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add ((sum_congr rfl fun u _ ↦ ?_).trans_le (key (3 * K) (by positivity) _))
    ((sum_congr rfl fun j _ ↦ ?_).trans_le (key (K / Real.log 2 ^ 2) (by positivity) _))
  · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    · field_simp
  · rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_pow zero_le_two,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have := (Real.log_pos one_lt_two).ne'
      field_simp

/-- An upper bound by a constant, a weighted sum of measurable functions and any function `G`,
integrated over an event of a probability space. -/
lemma setLIntegral_le_of_le_sum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (F : Set Ω) (c d : ℝ≥0∞) (s s' : Finset ℕ) (x y : ℕ → ℝ≥0∞)
    {p q : ℕ → Ω → ℝ≥0∞} (hp : ∀ u, Measurable (p u)) (hq : ∀ j, Measurable (q j))
    {f G : Ω → ℝ≥0∞} (h : ∀ᵐ ω ∂(μ.restrict F),
      f ω ≤ c + d * (∑ u ∈ s, x u * p u ω + ∑ j ∈ s', y j * q j ω) + G ω) :
    ∫⁻ ω in F, f ω ∂μ ≤ c + d * (∑ u ∈ s, x u * ∫⁻ ω, p u ω ∂μ + ∑ j ∈ s', y j * ∫⁻ ω, q j ω ∂μ) +
      ∫⁻ ω in F, G ω ∂μ := by
  have h1 : Measurable fun ω ↦ ∑ u ∈ s, x u * p u ω :=
    Finset.measurable_sum _ fun u _ ↦ (hp u).const_mul _
  have h2 : Measurable fun ω ↦ ∑ j ∈ s', y j * q j ω :=
    Finset.measurable_sum _ fun j _ ↦ (hq j).const_mul _
  have h3 : Measurable fun ω ↦ ∑ u ∈ s, x u * p u ω + ∑ j ∈ s', y j * q j ω := h1.add h2
  have h4 : Measurable fun ω ↦ c + d * (∑ u ∈ s, x u * p u ω + ∑ j ∈ s', y j * q j ω) :=
    (h3.const_mul d).const_add c
  refine (lintegral_mono_ae h).trans ?_
  rw [lintegral_add_left h4]
  gcongr
  refine (setLIntegral_le_lintegral _ _).trans_eq ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_const_mul _ h3, lintegral_add_left h1,
    lintegral_finsetSum _ fun u _ ↦ (hp u).const_mul _,
    lintegral_finsetSum _ fun j _ ↦ (hq j).const_mul _]
  simp only [lintegral_const_mul _ (hp _), lintegral_const_mul _ (hq _)]

omit [Fintype α] in
/-- One seed and one source point: the pathwise bound of `exists_forall_lintegral_onlineCount_le`,
integrated over the target stacks. The events `B u` contain the atypical samples of the round `u`,
and `Λ j` is the event that an optimal index is low in the block `j`. -/
lemma lintegral_onlineKernel_onlineCount_le_bad [Finite α] [DecidableEq α]
    {π : TransferAlgorithm α}
    {ν : Kernel α ℝ} [IsMarkovKernel ν] {s : Source α} {alg : Algorithm Unit α ℝ}
    (halg : ∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) = π.policy n (s, x))
    (T t₀ j₀ : ℕ) (a : α) {B : ℕ → Set (ℕ → α → ℝ)} (hB : ∀ u, MeasurableSet (B u))
    {Λ : ℕ → Set (Fin T → α × ℝ)} (hΛ : ∀ j, MeasurableSet (Λ j)) (c d : ℝ≥0∞)
    (g : (ℕ → α → ℝ) → ℝ≥0∞)
    (h : ∀ᵐ ω ∂(arrayMeasure ν), (pullCount (action alg) a T ω : ℝ≥0∞) ≤
      c + d * (∑ u ∈ Ico t₀ T, (u : ℝ≥0∞) * (B u).indicator 1 ω.2 +
        ∑ j ∈ Ico j₀ T, 2 ^ j * (Λ j).indicator 1 (histPairs (hist alg ω T))) + g ω.2) :
    ∫⁻ h, (onlineCount a h : ℝ≥0∞) ∂(onlineKernel π ν T s) ≤
      c + d * (∑ u ∈ Ico t₀ T, u * Bandits.streamMeasure ν (B u) +
        ∑ j ∈ Ico j₀ T, 2 ^ j * onlineKernel π ν T s (Λ j)) +
          ∫⁻ X, g X ∂(Bandits.streamMeasure ν) := by
  have hhist : Measurable fun ω : ProbSpace α ℝ ↦ histPairs (hist alg ω T) :=
    (measurable_histPairs T).comp (measurable_hist alg T)
  have hΛm (j : ℕ) : Measurable ((Λ j).indicator (1 : (Fin T → α × ℝ) → ℝ≥0∞)) :=
    measurable_one.indicator (hΛ j)
  have hBm (u : ℕ) : Measurable fun ω : ProbSpace α ℝ ↦
      (B u).indicator (1 : (ℕ → α → ℝ) → ℝ≥0∞) ω.2 :=
    (measurable_one.indicator (hB u)).comp measurable_snd
  have hsnd : (arrayMeasure ν).map Prod.snd = Bandits.streamMeasure ν := by
    rw [arrayMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  have h1 (u : ℕ) : ∫⁻ ω, (B u).indicator 1 ω.2 ∂(arrayMeasure ν) =
      Bandits.streamMeasure ν (B u) := by
    rw [← hsnd, ← lintegral_indicator_one (hB u),
      lintegral_map (measurable_one.indicator (hB u)) measurable_snd]
  have h2 (j : ℕ) : ∫⁻ ω, (Λ j).indicator 1 (histPairs (hist alg ω T)) ∂(arrayMeasure ν) =
      onlineKernel π ν T s (Λ j) := by
    rw [← lintegral_indicator_one (hΛ j), P013.lintegral_onlineKernel_eq_arrayMeasure halg T
      (hΛm j)]
  rw [P013.lintegral_onlineKernel_eq_arrayMeasure halg T (f := fun h ↦ (onlineCount a h : ℝ≥0∞))
    (measurable_from_top.comp (measurable_onlineCount a))]
  simp_rw [hist_eq_history, onlineCount_histPairs_history]
  rw [← setLIntegral_univ]
  refine (setLIntegral_le_of_le_sum Set.univ c d (Ico t₀ T) (Ico j₀ T) (fun u ↦ (u : ℝ≥0∞))
    (fun j ↦ 2 ^ j) (p := fun u ω ↦ (B u).indicator 1 ω.2)
    (q := fun j ω ↦ (Λ j).indicator 1 (histPairs (hist alg ω T))) (G := fun ω ↦ g ω.2)
    hBm (fun j ↦ (hΛm j).comp hhist) (by rwa [Measure.restrict_univ])).trans ?_
  simp only [h1, h2, setLIntegral_univ]
  gcongr
  exact (lintegral_prod_le _).trans_eq (by simp)

/-- The expected number of pulls of Capped-Transfer on an event of the source data: draw the seed,
then the source, then play. -/
lemma setLIntegral_cappedTransfer_onlineCount_eq {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (L : α → ℝ) (S : CappedSchedule) (ν ν' : Kernel α ℝ) [IsMarkovKernel ν] [IsMarkovKernel ν']
    (T : ℕ) {N : SourceSpace α → α → ℕ} (hN : Measurable N) (a : α) {E : Set (Source α)}
    (hE : MeasurableSet E) :
    ∫⁻ x in {x | x.1 ∈ E}, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) =
      ∫⁻ w, ∫⁻ ω' in sourceData N ⁻¹' E, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
        ∂(onlineKernel (seededCapped h𝓕 L S w) ν T (sourceData N ω')) ∂(sourceMeasure ν')
          ∂(seedMeasure α) := by
  have hcount : Measurable fun x : Source α × (Fin T → α × ℝ) ↦ (onlineCount a x.2 : ℝ≥0∞) :=
    measurable_from_top.comp ((measurable_onlineCount a).comp measurable_snd)
  have hE' : MeasurableSet {x : Source α × (Fin T → α × ℝ) | x.1 ∈ E} := measurable_fst hE
  rw [← lintegral_indicator hE',
    lintegral_gameMeasure_cappedTransfer h𝓕 L S ν' ν N T (hcount.indicator hE')]
  refine lintegral_congr fun w ↦ ?_
  rw [P013.lintegral_gameMeasure_eq hN ν' ν _ T (hcount.indicator hE'),
    ← lintegral_indicator (measurable_sourceData hN hE)]
  refine lintegral_congr fun ω' ↦ ?_
  by_cases h : sourceData N ω' ∈ E
  · rw [Set.indicator_of_mem (show ω' ∈ sourceData N ⁻¹' E from h)]
    exact lintegral_congr fun x ↦ Set.indicator_of_mem (by exact h) _
  · rw [Set.indicator_of_notMem (show ω' ∉ sourceData N ⁻¹' E from h), ← lintegral_zero]
    exact lintegral_congr fun x ↦ Set.indicator_of_notMem (by exact h) _

/-- One seed: the bound of `lintegral_onlineKernel_onlineCount_le_bad` at every source point whose
data are in `E`, integrated over the source. -/
lemma setLIntegral_onlineKernel_onlineCount_le_bad {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses)
    (L : α → ℝ) (S : CappedSchedule) {ν ν' : Kernel α ℝ} [IsMarkovKernel ν]
    (hν' : ν' ∈ unitBandits α) (T t₀ j₀ : ℕ) {N : SourceSpace α → α → ℕ} (hN : Measurable N) (a : α)
    {F : Set (SourceSpace α)} (hF : MeasurableSet F)
    {B : ℕ → Set (SourceSpace α × (ℕ → α → ℝ))} (hB : ∀ u, MeasurableSet (B u))
    {Λ : ℕ → Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hΛ : ∀ j, MeasurableSet (Λ j))
    (c d : ℝ≥0∞) (w : RoundingSeed α) (G : SourceSpace α → ℝ≥0∞)
    (h : ∀ ω' ∈ unitSourceSpace α, ω' ∈ F → ∫⁻ h, (onlineCount a h : ℝ≥0∞)
        ∂(onlineKernel (seededCapped h𝓕 L S w) ν T (sourceData N ω')) ≤
      c + d * (∑ u ∈ Ico t₀ T, u * Bandits.streamMeasure ν (Prod.mk ω' ⁻¹' B u) +
        ∑ j ∈ Ico j₀ T, 2 ^ j * onlineKernel (seededCapped h𝓕 L S w) ν T (sourceData N ω')
          {h | (w, (sourceData N ω', h)) ∈ Λ j}) + G ω') :
    ∫⁻ ω' in F, ∫⁻ h, (onlineCount a h : ℝ≥0∞)
        ∂(onlineKernel (seededCapped h𝓕 L S w) ν T (sourceData N ω')) ∂(sourceMeasure ν') ≤
      c + d * (∑ u ∈ Ico t₀ T, u * (sourceMeasure ν').prod (Bandits.streamMeasure ν) (B u) +
        ∑ j ∈ Ico j₀ T, 2 ^ j * gameMeasure ν' N ν (seededCapped h𝓕 L S w) T {x | (w, x) ∈ Λ j}) +
          ∫⁻ ω' in F, G ω' ∂(sourceMeasure ν') := by
  have hν'1 : IsMarkovKernel ν' := hν'.1
  have hq (j : ℕ) : Measurable fun ω' ↦ onlineKernel (seededCapped h𝓕 L S w) ν T (sourceData N ω')
      {h | (w, (sourceData N ω', h)) ∈ Λ j} := by
    have h1 := P013.measurable_onlineKernel_seeded (ν := ν) (π := seededCapped h𝓕 L S)
      (measurable_seededCapped h𝓕 L S) hN (hΛ j)
    exact h1.comp (g := fun q : RoundingSeed α × SourceSpace α ↦
      onlineKernel (seededCapped h𝓕 L S q.1) ν T (sourceData N q.2)
        {h | (q.1, (sourceData N q.2, h)) ∈ Λ j}) (f := fun ω' ↦ (w, ω')) measurable_prodMk_left
  refine (setLIntegral_le_of_le_sum F c d (Ico t₀ T) (Ico j₀ T) (fun u ↦ (u : ℝ≥0∞))
    (fun j ↦ 2 ^ j) (p := fun u ω' ↦ Bandits.streamMeasure ν (Prod.mk ω' ⁻¹' B u))
    (q := fun j ω' ↦ onlineKernel (seededCapped h𝓕 L S w) ν T (sourceData N ω')
      {h | (w, (sourceData N ω', h)) ∈ Λ j})
    (fun u ↦ measurable_measure_prodMk_left (hB u))
    hq (G := G) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem hF, ae_restrict_of_ae (ae_mem_unitSourceSpace hν'.2)]
      with ω' h1 h2 using h ω' h2 h1
  · simp only [Measure.prod_apply (hB _), P013.gameMeasure_section_apply _ hN (hΛ _)]

/-- The same for the learner: the bound holds for every seed and every source point whose data are
in `E`, and it is integrated over the stacks, the source and the seed. -/
lemma setLIntegral_cappedTransfer_onlineCount_le_bad [DecidableEq α] {𝓕 : Set (ℝ → ℝ)}
    (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ) (S : CappedSchedule) {ν ν' : Kernel α ℝ}
    [IsMarkovKernel ν] (hν' : ν' ∈ unitBandits α) (T t₀ j₀ : ℕ) {N : SourceSpace α → α → ℕ}
    (hN : Measurable N) (a : α) {E : Set (Source α)} (hE : MeasurableSet E)
    {B : ℕ → Set (SourceSpace α × (ℕ → α → ℝ))} (hB : ∀ u, MeasurableSet (B u))
    {Λ : ℕ → Set (RoundingSeed α × (Source α × (Fin T → α × ℝ)))} (hΛ : ∀ j, MeasurableSet (Λ j))
    (c d : ℝ≥0∞) (g : RoundingSeed α → SourceSpace α → (ℕ → α → ℝ) → ℝ≥0∞)
    (h : ∀ (w : RoundingSeed α), ∀ ω' ∈ unitSourceSpace α, sourceData N ω' ∈ E →
      ∀ alg : Algorithm Unit α ℝ, (∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
        (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) →
      ∀ᵐ ω ∂(arrayMeasure ν), (pullCount (action alg) a T ω : ℝ≥0∞) ≤ c +
        d * (∑ u ∈ Ico t₀ T, (u : ℝ≥0∞) * (B u).indicator 1 (ω', ω.2) +
          ∑ j ∈ Ico j₀ T, 2 ^ j *
            (Λ j).indicator 1 (w, (sourceData N ω', histPairs (hist alg ω T)))) + g w ω' ω.2) :
    ∫⁻ x in {x | x.1 ∈ E}, (onlineCount a x.2 : ℝ≥0∞)
        ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) ≤
      c + d * (∑ u ∈ Ico t₀ T, u * (sourceMeasure ν').prod (Bandits.streamMeasure ν) (B u) +
        ∑ j ∈ Ico j₀ T, 2 ^ j * ∫⁻ w, gameMeasure ν' N ν (seededCapped h𝓕 L S w) T
          {x | (w, x) ∈ Λ j} ∂(seedMeasure α)) +
        ∫⁻ w, ∫⁻ ω' in sourceData N ⁻¹' E, ∫⁻ X, g w ω' X
          ∂(Bandits.streamMeasure ν) ∂(sourceMeasure ν') ∂(seedMeasure α) := by
  have hν'1 : IsMarkovKernel ν' := hν'.1
  rw [setLIntegral_cappedTransfer_onlineCount_eq h𝓕 L S ν ν' T hN a hE, ← setLIntegral_univ]
  refine (setLIntegral_le_of_le_sum Set.univ c d (Ico t₀ T) (Ico j₀ T) (fun u ↦ (u : ℝ≥0∞))
    (fun j ↦ 2 ^ j)
    (p := fun u _ ↦ (sourceMeasure ν').prod (Bandits.streamMeasure ν) (B u))
    (q := fun j w ↦ gameMeasure ν' N ν (seededCapped h𝓕 L S w) T {x | (w, x) ∈ Λ j})
    (G := fun w ↦ ∫⁻ ω' in sourceData N ⁻¹' E, ∫⁻ X, g w ω' X
      ∂(Bandits.streamMeasure ν) ∂(sourceMeasure ν'))
    (fun u ↦ measurable_const)
    (fun j ↦ P013.measurable_gameMeasure_section (measurable_seededCapped h𝓕 L S) hN (hΛ j))
    (.of_forall fun w ↦ setLIntegral_onlineKernel_onlineCount_le_bad h𝓕 L S hν' T t₀ j₀ hN a
      (measurable_sourceData hN hE) hB hΛ c d w _ fun ω' hω' hω'E ↦ ?_)).trans_eq ?_
  · obtain ⟨alg, halg⟩ := exists_algorithm_section (seededCapped h𝓕 L S w) (sourceData N ω')
    exact lintegral_onlineKernel_onlineCount_le_bad halg T t₀ j₀ a
      (B := fun u ↦ Prod.mk ω' ⁻¹' B u) (fun u ↦ measurable_prodMk_left (hB u))
      (Λ := fun j ↦ {h | (w, (sourceData N ω', h)) ∈ Λ j})
      (fun j ↦ (hΛ j).preimage (by fun_prop)) c d (g w ω') (h w ω' hω' hω'E alg halg)
  · simp only [lintegral_const, measure_univ, mul_one, setLIntegral_univ]

end Expectation

open Classical in
/-- [INC-P016, proof of Theorem `thm:tight`, Steps 1, 2 and 4] **The bad rounds have a bounded
cost**, uniformly in the horizon, the source sizes, the instance of `Θ`, `d` and `L`. Suppose that,
for every seed and every source point whose data are in `E`, almost surely, `N_a(T)` is at most `c`,
plus the number of the rounds `t < T` with `u ≤ t ≤ m u` for some bad round `u ≥ t₀`, plus a
function `g` of the seed and of the stacks. Then the expectation of `N_a(T)` on `E` is at most
`c + m C` plus that of `g`. The constant `C` and the least threshold `t₂` for `t₀` depend on `K` and
on the schedule only; from `t₂` on, the conditions of `ae_forall_pull_consequences` on the schedule
hold. -/
lemma exists_forall_lintegral_onlineCount_le (S : CappedSchedule) {K : ℕ} (hK : 2 ≤ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ t₂ : ℕ, max K 3 ≤ t₂ ∧
      (∀ t, t₂ ≤ t → √(8 / S.rate t) ≤ S.margin t / 2 ∧
        cappedRate S.bonus S.grid t ≤ 2 * Real.log t) ∧
      ∀ {α : Type*} [Fintype α] [Nonempty α] [MeasurableSpace α] [MeasurableSingletonClass α],
      Fintype.card α = K → ∀ {𝓕 : Set (ℝ → ℝ)} (h𝓕 : 𝓕 ∈ unitDistanceClasses) (L : α → ℝ)
      {ν ν' : Kernel α ℝ}, (ν, ν') ∈ unitClosedDriftClass 𝓕 L →
      ∀ (t₀ : ℕ), t₂ ≤ t₀ → ∀ (T : ℕ) (N : SourceSpace α → α → ℕ), Measurable N →
      ∀ (a : α) (E : Set (Source α)), MeasurableSet E → ∀ (c : ℝ≥0∞) (m : ℕ), 1 ≤ m →
      ∀ g : RoundingSeed α → SourceSpace α → (ℕ → α → ℝ) → ℝ≥0∞,
      (∀ (w : RoundingSeed α), ∀ ω' ∈ unitSourceSpace α, sourceData N ω' ∈ E →
        ∀ alg : Algorithm Unit α ℝ, (∀ n (x : Fin n → α × ℝ), alg.policy n (pairsHist x, ()) =
          (seededCapped h𝓕 L S w).policy n (sourceData N ω', x)) →
        ∀ᵐ ω ∂(arrayMeasure ν), (pullCount (action alg) a T ω : ℝ≥0∞) ≤ c +
          (#{t ∈ range T | ∃ u, t₀ ≤ u ∧ u ≤ t ∧ t ≤ m * u ∧
            (¬ TypicalSamples S.rate ν ν' u ω.2 ω'.2 ∨
              HasLowOptimalIndex 𝓕 L S ν w u (sourceData N ω', histPairs (hist alg ω u)))} :
              ℝ≥0∞) + g w ω' ω.2) →
      ∫⁻ x in {x | x.1 ∈ E}, (onlineCount a x.2 : ℝ≥0∞)
          ∂(gameMeasure ν' N ν (cappedTransfer h𝓕 L S) T) ≤
        c + ENNReal.ofReal (m * C) + ∫⁻ w, ∫⁻ ω' in sourceData N ⁻¹' E, ∫⁻ X, g w ω' X
          ∂(Bandits.streamMeasure ν) ∂(sourceMeasure ν') ∂(seedMeasure α) := by
  obtain ⟨j₀, -, hj₀⟩ := exists_forall_optimal_index_block_le S
  obtain ⟨t₁, ht₁⟩ := Filter.eventually_atTop.1
    ((eventually_schedule_conditions S).and (S.tendsto_rate.eventually_ge_atTop 8))
  set C₀ : ℝ := (3 * K + K / Real.log 2 ^ 2) * ∑' n : ℕ, 1 / (n : ℝ) ^ 2 with hC₀
  have hC₀0 : 0 ≤ C₀ := mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
  refine ⟨2 * C₀, by positivity, max (max K 3) (max t₁ (2 ^ j₀)), le_max_left _ _,
    fun t ht ↦ (ht₁ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht))).1, ?_⟩
  intro α _ _ _ _ hcard 𝓕 h𝓕 L ν ν' hνν' t₀ ht₀ T N hN a E hE c m hm g hpath
  have hν1 : IsMarkovKernel ν := hνν'.1.1
  have hν'1 : IsMarkovKernel ν' := hνν'.2.1.1
  have hK0 : K ≤ t₀ := (le_max_left _ _).trans ((le_max_left _ _).trans ht₀)
  have h30 : 3 ≤ t₀ := (le_max_right _ _).trans ((le_max_left _ _).trans ht₀)
  have ht10 : t₁ ≤ t₀ := (le_max_left _ _).trans ((le_max_right _ _).trans ht₀)
  have hj0 : 2 ^ j₀ ≤ t₀ := (le_max_right _ _).trans ((le_max_right _ _).trans ht₀)
  -- the measurable events: atypical samples and low blocks
  set B : ℕ → Set (SourceSpace α × (ℕ → α → ℝ)) := fun u ↦
    toMeasurable ((sourceMeasure ν').prod (Bandits.streamMeasure ν))
      {p | ¬ TypicalSamples S.rate ν ν' u p.2 p.1.2} with hBdef
  have hB (u : ℕ) : MeasurableSet (B u) := measurableSet_toMeasurable _ _
  set Λ : ℕ → Set (RoundingSeed α × (Source α × (Fin T → α × ℝ))) := fun j ↦
    {p | ∃ (t : ℕ) (ht : t ≤ T), 2 ^ j ≤ t ∧ t < 2 ^ (j + 1) ∧ Fintype.card α ≤ t ∧
      HasLowOptimalIndex 𝓕 L S ν p.1 t (p.2.1, Fin.take t ht p.2.2)} with hΛdef
  have hΛ (j : ℕ) : MeasurableSet (Λ j) := measurableSet_exists_hasLowOptimalIndex 𝓕 L S ν T j
  refine (setLIntegral_cappedTransfer_onlineCount_le_bad h𝓕 L S hνν'.2.1 T t₀ j₀ hN a hE hB hΛ c
    (2 * m) g fun w ω' hω' hω'E alg halg ↦ ?_).trans ?_
  · filter_upwards [hpath w ω' hω' hω'E alg halg] with ω hω
    refine hω.trans ?_
    gcongr
    refine (card_filter_exists_bad_le hm hj0 (R' := fun j ↦
      (w, (sourceData N ω', histPairs (hist alg ω T))) ∈ Λ j)
        fun j u hu huT h1 h2 hlow ↦ ⟨u, huT.le, h1, h2, hcard.trans_le (hK0.trans hu), ?_⟩).trans ?_
    · rwa [take_histPairs_hist]
    · gcongr with u _ j _
      · split_ifs with hu
        · exact zero_le
        · rw [Set.indicator_of_mem (subset_toMeasurable _ _ hu), Pi.one_apply, mul_one]
      · by_cases hj : (w, (sourceData N ω', histPairs (hist alg ω T))) ∈ Λ j <;> simp [hj]
  · gcongr
    refine (mul_le_mul_right ((add_le_add (sum_le_sum fun u hu ↦ ?_) (sum_le_sum fun j hj ↦
      mul_le_mul_right (hj₀ h𝓕 L hνν' j (mem_Ico.1 hj).1 T N hN) _)).trans
        (sum_bad_bounds_le (Fintype.card α) (Nat.cast_nonneg _) t₀ j₀ T)) _).trans_eq ?_
    · have hut := (mem_Ico.1 hu).1
      rw [hBdef, measure_toMeasurable]
      exact mul_le_mul_right ((typical_samples (hK.trans_eq hcard.symm) S hνν'.1 hνν'.2.1
        (h30.trans hut)).2 (ht₁ u (ht10.trans hut)).2) _
    · rw [hcard, ← hC₀, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

end Incognita.P016
