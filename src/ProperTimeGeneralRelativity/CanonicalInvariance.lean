/-
Copyright (c) 2026 Eduardo Nava-Hernandez. All rights reserved.
Released under the NRS Noncommercial License 1.0.0 as described in the file LICENSE.
Authors: Eduardo Nava-Hernandez
-/
module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Tactic.Module

/-!

# Canonical invariance of the Gram defect

## i. Overview

For linear operators `A`, `B` on a complex inner product space, a unit vector `ψ`, a linear
isometric equivalence `U`, real scales `a`, `c` and real shifts `b`, `e`, set
`A' = a U A U⁻¹ + b`, `B' = c U B U⁻¹ + e` and `ψ' = U ψ`. The centered vectors are carried by
`U` and scaled, so the Gram defect `Var A · Var B − |⟪δA ψ, δB ψ⟫|²` scales by `a² c²`.
Its sign, and so whether a state carries the defect, does not depend on the representative of
the canonical class: on the base, the units, or the origin.

## ii. Key results

- `ProperTimeGR.CanonicalInvariance.centered_canon` : `δA' ψ' = a U (δA ψ)`.
- `ProperTimeGR.CanonicalInvariance.gramDefect_canon` : the defect scales by `a² c²`.
- `ProperTimeGR.CanonicalInvariance.gramDefect_canon_pos_iff` : its sign is invariant.

## iii. Table of contents

- A. Mean, centered vector and Gram defect
- B. The canonical representative

-/

@[expose] public section

open scoped InnerProductSpace ComplexConjugate

namespace ProperTimeGR
namespace CanonicalInvariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-!

## A. Mean, centered vector and Gram defect

-/

/-- The mean `Re ⟪ψ, A ψ⟫`. -/
noncomputable def mean (A : E →ₗ[ℂ] E) (ψ : E) : ℝ := (⟪ψ, A ψ⟫_ℂ).re

/-- The centered vector `A ψ − ⟨A⟩ ψ`. -/
noncomputable def centered (A : E →ₗ[ℂ] E) (ψ : E) : E := A ψ - ((mean A ψ : ℝ) : ℂ) • ψ

/-- The Gram defect of the centered vectors: `Var A · Var B − |⟪δA ψ, δB ψ⟫|²`. -/
noncomputable def gramDefect (A B : E →ₗ[ℂ] E) (ψ : E) : ℝ :=
  ‖centered A ψ‖ ^ 2 * ‖centered B ψ‖ ^ 2 - ‖⟪centered A ψ, centered B ψ⟫_ℂ‖ ^ 2

/-!

## B. The canonical representative

-/

/-- The canonical representative `a U A U⁻¹ + b`. -/
noncomputable def canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) : E →ₗ[ℂ] E :=
  (a : ℂ) • (U.toLinearEquiv.toLinearMap ∘ₗ A ∘ₗ U.symm.toLinearEquiv.toLinearMap) +
    (b : ℂ) • LinearMap.id

lemma canon_apply_map (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) (ψ : E) :
    canon U a b A (U ψ) = (a : ℂ) • U (A ψ) + (b : ℂ) • U ψ := by
  simp [canon]

lemma mean_canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    mean (canon U a b A) (U ψ) = a * mean A ψ + b := by
  rw [mean, canon_apply_map, inner_add_right, inner_smul_right, inner_smul_right,
    LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    inner_self_eq_norm_sq_to_K, hψ]
  simp [mean]

/-- The centered vector of the representative is the centered vector carried by `U`, scaled. -/
theorem centered_canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    centered (canon U a b A) (U ψ) = (a : ℂ) • U (centered A ψ) := by
  rw [centered, centered, mean_canon U a b A hψ, canon_apply_map, map_sub, map_smul]
  push_cast
  module

lemma norm_sq_centered_canon (U : E ≃ₗᵢ[ℂ] E) (a b : ℝ) (A : E →ₗ[ℂ] E) {ψ : E}
    (hψ : ‖ψ‖ = 1) :
    ‖centered (canon U a b A) (U ψ)‖ ^ 2 = a ^ 2 * ‖centered A ψ‖ ^ 2 := by
  rw [centered_canon U a b A hψ, norm_smul, LinearIsometryEquiv.norm_map, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs]

lemma inner_centered_canon (U : E ≃ₗᵢ[ℂ] E) (a b c e : ℝ) (A B : E →ₗ[ℂ] E) {ψ : E}
    (hψ : ‖ψ‖ = 1) :
    ⟪centered (canon U a b A) (U ψ), centered (canon U c e B) (U ψ)⟫_ℂ =
      ((a * c : ℝ) : ℂ) * ⟪centered A ψ, centered B ψ⟫_ℂ := by
  rw [centered_canon U a b A hψ, centered_canon U c e B hψ, inner_smul_left, inner_smul_right,
    LinearIsometryEquiv.inner_map_map, Complex.conj_ofReal]
  push_cast
  ring

/-- **Canonical invariance.** The Gram defect of the canonical representative is `a² c²` times
the Gram defect of the original pair. -/
theorem gramDefect_canon (U : E ≃ₗᵢ[ℂ] E) (a b c e : ℝ) (A B : E →ₗ[ℂ] E) {ψ : E}
    (hψ : ‖ψ‖ = 1) :
    gramDefect (canon U a b A) (canon U c e B) (U ψ) = a ^ 2 * c ^ 2 * gramDefect A B ψ := by
  rw [gramDefect, gramDefect, norm_sq_centered_canon U a b A hψ,
    norm_sq_centered_canon U c e B hψ, inner_centered_canon U a b c e A B hψ, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- The sign of the Gram defect is an invariant of the canonical class. -/
theorem gramDefect_canon_pos_iff (U : E ≃ₗᵢ[ℂ] E) {a c : ℝ} (b e : ℝ) (ha : a ≠ 0) (hc : c ≠ 0)
    (A B : E →ₗ[ℂ] E) {ψ : E} (hψ : ‖ψ‖ = 1) :
    0 < gramDefect (canon U a b A) (canon U c e B) (U ψ) ↔ 0 < gramDefect A B ψ := by
  rw [gramDefect_canon U a b c e A B hψ]
  exact mul_pos_iff_of_pos_left (by positivity)

end CanonicalInvariance
end ProperTimeGR
