import DesideGram

/- Copyright 2026 The Omega Institute.
   Adapted from TrureTuring 8772142b03ed2c4a4fa739221198d4fb17e58ac8.
   SPDX-License-Identifier: Apache-2.0
   Modified for the frozen Mathlib-only 0654 target and strict default limits. -/

open Matrix Polynomial
open scoped ComplexOrder

namespace Deside0654

theorem singularMoment_witness (n : ℕ) :
    DesideKalaCerf.singularMoment witness n = ∑ x : Fin 4 × Fin 4, Real.sqrt (eigenQ x : ℝ) ^ n := by
  unfold DesideKalaCerf.singularMoment
  let h := (Matrix.posSemidef_self_mul_conjTranspose (DesideKalaCerf.realign witness)).isHermitian
  let e : Fin (Fintype.card (Fin 4 × Fin 4)) ≃ (Fin 4 × Fin 4) :=
    Fintype.equivOfCardEq (Fintype.card_fin _)
  calc
    (∑ i, Real.sqrt (h.eigenvalues₀ i) ^ n) =
        ∑ x, Real.sqrt (h.eigenvalues x) ^ n := by
      change _ = ∑ x : Fin 4 × Fin 4, Real.sqrt (h.eigenvalues₀ (e.symm x)) ^ n
      exact (e.symm.sum_comp (fun i => Real.sqrt (h.eigenvalues₀ i) ^ n)).symm
    _ = _ := spectral_sum_eq_of_charpoly_prod h (fun x => (eigenQ x : ℝ))
      (fun t => Real.sqrt t ^ n) gram_charpoly

theorem singularMoments :
    DesideKalaCerf.singularMoment witness 1 = (104 + Real.sqrt 7) / 105 ∧
    DesideKalaCerf.singularMoment witness 2 = 2984 / 3675 ∧
    DesideKalaCerf.singularMoment witness 3 = 337583 / 463050 + Real.sqrt 7 / 661500 := by
  have h₁₈₉ : Real.sqrt (189 ^ 2 / 210 ^ 2) = 189 / 210 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : 0 ≤ (189 : ℝ)),
      Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have h₄₉ : Real.sqrt (49 / 210 ^ 2) = 7 / 210 := by
    rw [Real.sqrt_div (by positivity), show (49 : ℝ) = 7 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (7 : ℝ)), Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have h₇ : Real.sqrt (7 / 210 ^ 2) = Real.sqrt 7 / 210 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have h₄ : Real.sqrt (4 / 210 ^ 2) = 2 / 210 := by
    rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq (by norm_num : 0 ≤ (210 : ℝ))]
  have hs : ∀ x : Fin 4 × Fin 4, Real.sqrt (eigenQ x : ℝ) =
      if x = (0, 0) then 189 / 210
      else if x.1 = 0 ∨ x.2 = 0 then 0
      else if x = (1, 1) then 7 / 210
      else if x.1 = x.2 then Real.sqrt 7 / 210 else 2 / 210 := by
    intro x
    unfold eigenQ
    split_ifs <;> push_cast <;> simp [h₁₈₉, h₄₉, h₇, h₄]
  have hsq : Real.sqrt 7 ^ 2 = 7 := Real.sq_sqrt (by norm_num)
  have hcube : Real.sqrt 7 ^ 3 = 7 * Real.sqrt 7 := by rw [pow_succ, hsq]
  have hsum (n : ℕ) : DesideKalaCerf.singularMoment witness n =
      (189 / 210 : ℝ) ^ n + (7 / 210 : ℝ) ^ n +
        2 * (Real.sqrt 7 / 210) ^ n + 6 * (2 / 210 : ℝ) ^ n + 6 * (0 : ℝ) ^ n := by
    rw [singularMoment_witness]
    simp only [hs, Fintype.sum_prod_type, Fin.sum_univ_four]
    -- Each conditional has closed Fin indices after the two finite sums expand.
    simp (config := { decide := true })
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [hsum]
    ring
  · rw [hsum]
    simp only [div_pow, hsq]
    ring
  · rw [hsum]
    simp only [div_pow, hcube]
    ring

theorem violation : 1 < DesideKalaCerf.criterion witness := by
  obtain ⟨hr₁, hr₂, hr₃⟩ := singularMoments
  obtain ⟨hw₁, hw₂, hw₃⟩ := weakMoments
  have hs : (5 : ℝ) / 2 < Real.sqrt 7 := by
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 5 / 2 by norm_num)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by norm_num)
  have hweak : (69 / 70 : ℝ) ^ 3 - 3 * (69 / 70) * (11927 / 14700) +
      2 * (56264 / 77175) = 25517 / 1543500 := by norm_num
  rw [DesideKalaCerf.criterion, hr₁, hr₂, hr₃, hw₁, hw₂, hw₃, hweak, abs_of_nonneg (by norm_num)]
  linarith only [hs]

/-- A PPT density matrix on two four-dimensional factors strictly violates (D17). -/
theorem result : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨hρ, htrace, hppt⟩ := witness_ppt
  exact (not_lt_of_ge (h 4 (by decide) witness hρ htrace hppt)) violation


end Deside0654
