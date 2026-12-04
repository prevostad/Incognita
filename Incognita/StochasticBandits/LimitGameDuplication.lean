/-
Copyright (c) 2026 Incognita contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Incognita contributors
-/
module

public import Incognita.StochasticBandits.LimitGame

/-! # The duplication of an arm in the limit game

The map `J : Ω^{(K+1)} → Ω^{(K)}` of [INC-P001, Lemma `lem:g-act`(iii)], which runs a limit policy
on `K + 1` arms on `K` arms, the extra arm being a second copy of a given arm.

The `K + 1` arms are `Option α`: the arms `some k`, `k : α`, and the extra arm `none`. The paper
duplicates its arm `1` into the arm `K + 1`; here any arm `k₀ : α` is duplicated into `none`:

`J(x', a')_k = (x'_{some k} + 1{k = k₀} x'_{none}, a'_{some k} + 1{k = k₀} a'_{none})`.

## Main definitions

* `Incognita.StochasticBandits.LimitGame.dupPath α k₀`: the path map `x' ↦ J(x', ·).1`.
* `Incognita.StochasticBandits.LimitGame.dupMap α k₀`: the map `J` of the canonical spaces.

## Checks

* `measurable_dupMap`: `J` is measurable (it is continuous), so the image `Q'.map (dupMap α k₀)` of
  a measure is the paper's `J_# Q'`, not a junk value.
* `dupMap_fst_apply`, `dupMap_snd_apply` (known case): the coordinates of `J` are the paper's.
-/

@[expose] public section

open MeasureTheory

open scoped unitInterval

namespace Incognita.StochasticBandits.LimitGame

variable (α : Type*) [DecidableEq α]

/-- The path `t ↦ (x_{some k}(t) + 1{k = k₀} x_{none}(t))_k` on the arms `α` of a path `x` on the
arms `Option α`: the coordinate of the extra arm `none` is added to that of the arm `k₀`. -/
def dupPath (k₀ : α) (x : C(I, Option α → ℝ)) : C(I, α → ℝ) :=
  (⟨fun v k ↦ v (some k) + if k = k₀ then v none else 0, by
    refine continuous_pi fun k ↦ ?_
    split_ifs <;> fun_prop⟩ : C(Option α → ℝ, α → ℝ)).comp x

/-- The **duplication map** `J : Ω^{(K+1)} → Ω^{(K)}` [INC-P001, Lemma `lem:g-act`(iii)], with the
arms `Option α` on the left and `α` on the right:
`J(x', a') = ((x'_{some k} + 1{k = k₀} x'_{none})_k, (a'_{some k} + 1{k = k₀} a'_{none})_k)`. The
image `J_# Q'` of a policy `Q'` on `K + 1` arms plays the `K`-armed game, the arm `none` being a
second copy of the arm `k₀`. The paper takes `k₀ = 1` and the extra arm `K + 1`. -/
def dupMap (k₀ : α) (ω : Omega (Option α)) : Omega α :=
  (dupPath α k₀ ω.1, dupPath α k₀ ω.2)

/-- **Known case**: the coordinates of the paths of `J(x', a')` are the paper's,
`J(x', a').1_k(t) = x'_{some k}(t) + 1{k = k₀} x'_{none}(t)`. -/
@[simp]
lemma dupMap_fst_apply (k₀ : α) (ω : Omega (Option α)) (t : I) (k : α) :
    (dupMap α k₀ ω).1 t k = ω.1 t (some k) + if k = k₀ then ω.1 t none else 0 :=
  rfl

/-- **Known case**: `J(x', a').2_k(t) = a'_{some k}(t) + 1{k = k₀} a'_{none}(t)`. -/
@[simp]
lemma dupMap_snd_apply (k₀ : α) (ω : Omega (Option α)) (t : I) (k : α) :
    (dupMap α k₀ ω).2 t k = ω.2 t (some k) + if k = k₀ then ω.2 t none else 0 :=
  rfl

/-- The path map of the duplication is continuous for the compact-open topologies. -/
lemma continuous_dupPath (k₀ : α) : Continuous (dupPath α k₀) :=
  ContinuousMap.continuous_postcomp _

/-- The duplication map `J` is measurable (it is continuous), so `Q'.map (dupMap α k₀)` is the
paper's image measure `J_# Q'`. -/
lemma measurable_dupMap [Finite α] (k₀ : α) : Measurable (dupMap α k₀) := by
  have h := continuous_dupPath α k₀
  exact Continuous.measurable (by unfold dupMap; fun_prop)

end Incognita.StochasticBandits.LimitGame
