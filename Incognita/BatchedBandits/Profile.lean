/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.BatchedBandits.Grid

/-! # Prefixes of grids, exact continuations and profiles

The objects of [INC-P011, Definitions `def:exact` and `def:profile`], used to build a grid against
a learner one batch end at a time.

* A **prefix** (`GridPrefix K`) is a finite beginning `t 1 < ⋯ < t len` of a grid for `K` arms,
  `len ≥ 1`, `max 2 K ≤ t 1`. A grid **extends** it (`Grid.Extends`) if its first `len` ends are
  those of the prefix.
* For `x > 1`, the **exact continuation** `E_x(p)` of a prefix (`GridPrefix.exactSeq p x`) extends
  it by `t (ℓ + 1) = ⌈t ℓ ^ x⌉` for `ℓ ≥ len`; a grid is **eventually exact** for `x`
  (`Grid.IsEventuallyExact`) if `t (ℓ + 1) = ⌈t ℓ ^ x⌉` from some rank on. That `E_x(p)` is a grid
  is [INC-P011, Lemma `lem:exact`], a frozen statement: here it is only a sequence of naturals.
* A **profile** (`IsProfile φ`) is a family `φ : Grid K → ℕ → ℝ` of non-negative, non-decreasing
  functions of the round `t ≥ 1` such that, up to the end of batch `ℓ + 1`, `φ g` depends on the
  grid only through its first `ℓ` ends. For a learner of the doubly anytime model `𝓜_0`, the
  expected count of an arm and the regret are profiles [INC-P011, Lemma `lem:prefix`].

Rounds `t` are those of the paper (`t ≥ 1`); a count `N_a(t)` of the paper is LML's
`pullCount IT.action a t` (pulls in the 0-based rounds `0, …, t - 1`), with no shift, so a profile
takes the paper's round as its argument. The value `φ g 0` is not part of a profile.

## Main definitions

* `Incognita.BatchedBandits.GridPrefix K`, `Incognita.BatchedBandits.Grid.Extends g p`.
* `Incognita.BatchedBandits.GridPrefix.exactSeq p x`: the exact continuation `E_x(p)`.
* `Incognita.BatchedBandits.Grid.IsEventuallyExact g x`.
* `Incognita.BatchedBandits.IsProfile φ`.

## Main statements

* `GridPrefix.exactSeq_of_le`, `GridPrefix.exactSeq_succ_of_le`: the two cases of the definition
  of `E_x(p)` (known cases).
* `Grid.isEventuallyExact_doublyExp`, `Grid.not_isEventuallyExact_sequential`: the doubly
  exponential grid is eventually exact for `x = 2`, the sequential grid is not (witness and
  exclusion).
* `isProfile_const`: a family that does not depend on the grid, non-negative and non-decreasing on
  the rounds `t ≥ 1`, is a profile (witness).
* `not_isProfile_t_one`: the family `φ g t = t 1`, which reads the end of the first batch during
  that batch, is not a profile when a grid has a successor (exclusion).
-/

@[expose] public section

namespace Incognita.BatchedBandits

/-- A **prefix** of a grid for `K` arms [INC-P011, Definition `def:exact`]: a finite sequence of
integers `t 1 < t 2 < ⋯ < t len`, with `len ≥ 1` and `max 2 K ≤ t 1`. Only the values `t j` with
`1 ≤ j ≤ len` are part of the prefix; the others are never read (`Grid.Extends`,
`GridPrefix.exactSeq`). -/
structure GridPrefix (K : ℕ) where
  /-- The number `m ≥ 1` of ends of the prefix. -/
  len : ℕ
  /-- The ends `t 1, …, t len` (the other values are not part of the prefix). -/
  t : ℕ → ℕ
  /-- A prefix has at least one end. -/
  one_le_len : 1 ≤ len
  /-- The first end is at least `max 2 K`, as for a grid. -/
  le_t_one : max 2 K ≤ t 1
  /-- The ends of the prefix increase strictly. -/
  lt_succ : ∀ j, 1 ≤ j → j < len → t j < t (j + 1)

namespace GridPrefix

variable {K : ℕ}

/-- The **exact continuation** `E_x(p)` of a prefix `p` [INC-P011, Definition `def:exact`]: the
sequence `t 0 = 0`, `t j = p.t j` for `1 ≤ j ≤ len`, and `t (ℓ + 1) = ⌈t ℓ ^ x⌉` for `ℓ ≥ len`
(real power, ceiling in `ℕ`). The paper uses it for `x > 1`, where it is a grid
[INC-P011, Lemma `lem:exact`]. -/
noncomputable def exactSeq (p : GridPrefix K) (x : ℝ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => if j + 1 ≤ p.len then p.t (j + 1) else ⌈((exactSeq p x j : ℕ) : ℝ) ^ x⌉₊

@[simp]
lemma exactSeq_zero (p : GridPrefix K) (x : ℝ) : p.exactSeq x 0 = 0 := rfl

/-- **Known case**: the exact continuation starts with the prefix. -/
lemma exactSeq_of_le (p : GridPrefix K) (x : ℝ) {j : ℕ} (hj : 1 ≤ j) (hjm : j ≤ p.len) :
    p.exactSeq x j = p.t j := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  simp [exactSeq, hjm]

/-- **Known case**: after the prefix, the exact continuation makes exact steps. -/
lemma exactSeq_succ_of_le (p : GridPrefix K) (x : ℝ) {ℓ : ℕ} (hℓ : p.len ≤ ℓ) :
    p.exactSeq x (ℓ + 1) = ⌈((p.exactSeq x ℓ : ℕ) : ℝ) ^ x⌉₊ := by
  simp [exactSeq, show ¬ ℓ + 1 ≤ p.len by omega]

end GridPrefix

namespace Grid

variable {K : ℕ}

/-- A grid `g` **extends** a prefix `p` [INC-P011, Definition `def:exact`] if its first `p.len`
ends are those of `p`: `g.t j = p.t j` for `1 ≤ j ≤ p.len`. -/
def Extends (g : Grid K) (p : GridPrefix K) : Prop :=
  ∀ j, 1 ≤ j → j ≤ p.len → g.t j = p.t j

/-- A grid is **eventually exact** for `x` [INC-P011, Definition `def:exact`] if there is `ℓ₀`
such that `t (ℓ + 1) = ⌈t ℓ ^ x⌉` (real power, ceiling in `ℕ`) for every `ℓ ≥ ℓ₀`. -/
def IsEventuallyExact (g : Grid K) (x : ℝ) : Prop :=
  ∃ ℓ₀, ∀ ℓ, ℓ₀ ≤ ℓ → g.t (ℓ + 1) = ⌈((g.t ℓ : ℕ) : ℝ) ^ x⌉₊

/-- `⌈n ^ 2⌉₊ = n ^ 2` for the real power of a natural number. -/
private lemma ceil_rpow_two (n : ℕ) : ⌈((n : ℕ) : ℝ) ^ (2 : ℝ)⌉₊ = n ^ 2 := by
  rw [Real.rpow_two, ← Nat.cast_pow, Nat.ceil_natCast]

/-- **Witness**: the doubly exponential grid `𝖣_s` (`t ℓ = s ^ 2 ^ (ℓ - 1)`) is eventually exact
for `x = 2`, from the rank `1`. -/
lemma isEventuallyExact_doublyExp {s : ℕ} (hs : max 2 K ≤ s) :
    (doublyExp s hs).IsEventuallyExact 2 :=
  ⟨1, fun ℓ hℓ ↦ by
    rw [ceil_rpow_two, doublyExp_t hℓ, doublyExp_t (by omega), ← pow_mul,
      show ℓ + 1 - 1 = (ℓ - 1) + 1 by omega, pow_succ]⟩

/-- **Exclusion**: the sequential grid `𝖲_s` (`t ℓ = s + ℓ - 1`) is not eventually exact for
`x = 2`: `s + ℓ ≠ (s + ℓ - 1) ^ 2` once `s + ℓ - 1 ≥ 2`. -/
lemma not_isEventuallyExact_sequential {s : ℕ} (hs : max 2 K ≤ s) :
    ¬ (sequential s hs).IsEventuallyExact 2 := by
  rintro ⟨ℓ₀, h⟩
  have h2 : 2 ≤ s := (le_max_left 2 K).trans hs
  have := h (ℓ₀ + 1) (by omega)
  rw [ceil_rpow_two, sequential_t (by omega), sequential_t (by omega)] at this
  obtain ⟨n, hn⟩ : ∃ n, s + (ℓ₀ + 1) - 1 = n + 2 := ⟨s + ℓ₀ - 2, by omega⟩
  rw [hn, show s + (ℓ₀ + 1 + 1) - 1 = n + 3 by omega] at this
  nlinarith

/-- **Known case**: a grid extends the prefix made of its own first `m ≥ 1` ends. -/
lemma extends_self (g : Grid K) {m : ℕ} (hm : 1 ≤ m) :
    g.Extends ⟨m, g.t, hm, g.le_t_one, fun _ _ _ ↦ g.strictMono (Nat.lt_succ_self _)⟩ :=
  fun _ _ _ ↦ rfl

end Grid

/-- A **profile** [INC-P011, Definition `def:profile`]: a family `φ = (φ g)` indexed by the grids,
of functions of the round `t ≥ 1` (the paper's rounds, from `1`), such that
(a) for every grid `g`, `t ↦ φ g t` is non-negative and non-decreasing on the rounds `t ≥ 1`;
(b) for all grids `g, g'` and every `ℓ` such that `g.t j = g'.t j` for `1 ≤ j ≤ ℓ`,
`φ g t = φ g' t` for every round `1 ≤ t ≤ min (g.t (ℓ + 1)) (g'.t (ℓ + 1))`.
The paper's `φ_g` is defined on `{1, 2, …}` with values in `[0, ∞)`; the value `φ g 0` is not
constrained. -/
structure IsProfile {K : ℕ} (φ : Grid K → ℕ → ℝ) : Prop where
  /-- (a) The values at the rounds `t ≥ 1` are non-negative. -/
  nonneg : ∀ g t, 1 ≤ t → 0 ≤ φ g t
  /-- (a) Each `φ g` is non-decreasing on the rounds `t ≥ 1`. -/
  monotoneOn : ∀ g, MonotoneOn (φ g) (Set.Ici 1)
  /-- (b) Up to the end of batch `ℓ + 1`, `φ g` depends on `g` only through `t 1, …, t ℓ`. -/
  eq_of_t_eq : ∀ (g g' : Grid K) (ℓ : ℕ), (∀ j, 1 ≤ j → j ≤ ℓ → g.t j = g'.t j) →
    ∀ t, 1 ≤ t → t ≤ min (g.t (ℓ + 1)) (g'.t (ℓ + 1)) → φ g t = φ g' t

/-- **Witness**: a family that does not depend on the grid, non-negative and non-decreasing on the
rounds `t ≥ 1` (for instance `t ↦ log t`), is a profile. -/
lemma isProfile_const {K : ℕ} {f : ℕ → ℝ} (h0 : ∀ t, 1 ≤ t → 0 ≤ f t)
    (hf : MonotoneOn f (Set.Ici 1)) : IsProfile (fun _ : Grid K ↦ f) :=
  ⟨fun _ ↦ h0, fun _ ↦ hf, fun _ _ _ _ _ _ _ ↦ rfl⟩

/-- **Exclusion**: the family `φ g t = t 1`, which knows the end of the first batch during that
batch, is not a profile: on the sequential grids `𝖲_s` and `𝖲_(s+1)` (no common end, `ℓ = 0`),
it differs at the round `1`. -/
lemma not_isProfile_t_one {K : ℕ} : ¬ IsProfile (fun (g : Grid K) (_ : ℕ) ↦ (g.t 1 : ℝ)) := by
  intro h
  set s := max 2 K
  have h1 : max 2 K ≤ s := le_rfl
  have h2 : max 2 K ≤ s + 1 := Nat.le_succ_of_le le_rfl
  have hs : 1 ≤ s := (show 1 ≤ 2 by norm_num).trans (le_max_left 2 K)
  have := h.eq_of_t_eq (Grid.sequential s h1) (Grid.sequential (s + 1) h2) 0
    (fun j hj hj0 ↦ absurd hj0 (by omega)) 1 le_rfl (by
      simp only [zero_add, Grid.sequential_t le_rfl]
      omega)
  simp only [Grid.sequential_t le_rfl, Nat.cast_inj] at this
  omega

end Incognita.BatchedBandits
