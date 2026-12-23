import QutritSpectrum

open Matrix
open scoped Matrix ComplexOrder

namespace DesideQutrit

private theorem singular_split (n : ℕ) :
    DesideKalaCerf.singularMoment witness n =
      (∑ i : Fin 3, (Real.sqrt (eig i) / 6247)^n) + 6 * (100 / 6247 : ℝ)^n := by
  have hscale (x : ℝ) : Real.sqrt (x / 6247^2) = Real.sqrt x / 6247 := by
    rw [Real.sqrt_div' x (by positivity), Real.sqrt_sq (by norm_num : 0 ≤ (6247 : ℝ))]
  have h100 : Real.sqrt (10000 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = 100 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [singular_moment_formula, Fintype.sum_sum_type]
  simp only [normEval, Sum.elim_inl, Sum.elim_inr, hscale, h100, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

private theorem eig_sqrt_nonneg (i : Fin 3) : 0 ≤ eig i :=
  gram_psd.eigenvalues_nonneg i

theorem singular_two : DesideKalaCerf.singularMoment witness 2 = 25501029/6247^2 := by
  rw [singular_split]
  simp only [div_pow, Real.sq_sqrt (eig_sqrt_nonneg _), ← Finset.sum_div, eig_trace]
  norm_num

theorem singular_brackets :
    6505/6247 < DesideKalaCerf.singularMoment witness 1 ∧
    DesideKalaCerf.singularMoment witness 3 < 125429933662/6247^3 := by
  obtain ⟨e,he⟩ := eig_brackets
  have hlo (i : Fin 3) : 0 ≤ lo i := by fin_cases i <;> norm_num [lo]
  have hhi (i : Fin 3) : 0 ≤ hi i := by fin_cases i <;> norm_num [hi]
  have hbr (i : Fin 3) : lo i < Real.sqrt (eig (e i)) ∧ Real.sqrt (eig (e i)) < hi i := by
    have h₁ := Real.sqrt_lt_sqrt (sq_nonneg (lo i)) (he i).1
    have h₂ := Real.sqrt_lt_sqrt (eig_sqrt_nonneg (e i)) (he i).2
    rw [Real.sqrt_sq (hlo i)] at h₁
    rw [Real.sqrt_sq (hhi i)] at h₂
    exact ⟨h₁,h₂⟩
  have hsum₁ : (∑ i : Fin 3, lo i / 6247) <
      ∑ i : Fin 3, Real.sqrt (eig (e i)) / 6247 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      div_lt_div_of_pos_right (hbr i).1 (by norm_num)
  have hsum₃ : (∑ i : Fin 3, (Real.sqrt (eig (e i)) / 6247)^3) <
      ∑ i : Fin 3, (hi i / 6247)^3 :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ =>
      pow_lt_pow_left₀ (div_lt_div_of_pos_right (hbr i).2 (by norm_num))
        (by positivity) (by decide)
  rw [Equiv.sum_comp e (fun i => Real.sqrt (eig i) / 6247)] at hsum₁
  rw [Equiv.sum_comp e (fun i => (Real.sqrt (eig i) / 6247)^3)] at hsum₃
  constructor
  · rw [singular_split]
    simp only [pow_one]
    have hl : (∑ i : Fin 3, lo i / 6247) = (5905 : ℝ)/6247 := by
      norm_num [Fin.sum_univ_three, lo]
    rw [hl] at hsum₁
    linarith only [hsum₁]
  · rw [singular_split]
    have hh : (∑ i : Fin 3, (hi i / 6247)^3) =
        (125429933662 : ℝ)/6247^3 - 6 * (100/6247 : ℝ)^3 := by
      norm_num [Fin.sum_univ_three, hi]
    rw [hh] at hsum₃
    linarith only [hsum₃]

theorem criterion_lower : (253170719611 : ℝ)/243789231223 <
    DesideKalaCerf.criterion witness := by
  obtain ⟨h₁,h₃⟩ := singular_brackets
  obtain ⟨hw₁,hw₂,hw₃⟩ := weak_moments
  unfold DesideKalaCerf.criterion
  dsimp only
  rw [singular_two, hw₁, hw₂, hw₃]
  norm_num at h₁ h₃ ⊢
  linarith only [h₁,h₃]

/-- The exact D17 criterion is violated by the explicit PPT qutrit state. -/
theorem qutrit_ppt_violation :
    ∃ ρ : DesideKalaCerf.BipartiteMatrix 3,
      ρ.PosSemidef ∧ ρ.trace = 1 ∧ (DesideKalaCerf.partialTranspose ρ).PosSemidef ∧
        1 < DesideKalaCerf.criterion ρ :=
  ⟨witness, witness_ppt.1, witness_ppt.2.1, witness_ppt.2.2,
    (by norm_num : (1 : ℝ) < 253170719611 / 243789231223).trans criterion_lower⟩

end DesideQutrit
