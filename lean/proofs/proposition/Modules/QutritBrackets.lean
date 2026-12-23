import QutritWitness

open Matrix Polynomial
open scoped Matrix ComplexOrder

namespace DesideQutrit

def gramZ : Matrix (Fin 3) (Fin 3) ℤ := blockZ * blockZᵀ

def gramR : Matrix (Fin 3) (Fin 3) ℝ := gramZ.map (Int.castRingHom ℝ)

private def gramData : Matrix (Fin 3) (Fin 3) ℤ :=
  !![170400,52800,142500; 52800,260004,512700; 142500,512700,25010625]

private theorem gram_entries : gramZ = gramData := by decide +kernel

noncomputable def cubic : ℝ[X] :=
  X^3 - 25441029 * X^2 + 10523022344100 * X - 996005996001000000

theorem gram_charpoly : gramR.charpoly = cubic := by
  apply Polynomial.funext
  intro x
  rw [Matrix.eval_charpoly, Matrix.det_fin_three]
  unfold gramR
  rw [gram_entries]
  norm_num [cubic, gramData, Matrix.scalar_apply, Matrix.diagonal_apply]
  ring

theorem gram_psd : gramR.PosSemidef := by
  have h : gramR = (blockZ.map (Int.castRingHom ℝ)) *
      (blockZ.map (Int.castRingHom ℝ))ᵀ := by
    unfold gramR gramZ
    rw [Matrix.map_mul, Matrix.transpose_map]
  rw [h, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_self_mul_conjTranspose _

noncomputable def eig (i : Fin 3) : ℝ := gram_psd.isHermitian.eigenvalues i

private theorem bracket_root (f : ℝ → ℝ) (hf : Continuous f)
    (a b : ℝ) (hab : a < b)
    (h : (f a < 0 ∧ 0 < f b) ∨ (f b < 0 ∧ 0 < f a)) :
    ∃ x ∈ Set.Ioo a b, f x = 0 := by
  have hex : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases h with h | h
    · exact intermediate_value_Icc hab.le hf.continuousOn ⟨h.1.le,h.2.le⟩
    · exact intermediate_value_Icc' hab.le hf.continuousOn ⟨h.1.le,h.2.le⟩
  obtain ⟨x,hx,h0⟩ := hex
  have ha : x ≠ a := by
    rintro rfl
    rcases h with h | h <;> linarith only [h.1,h.2,h0]
  have hb : x ≠ b := by
    rintro rfl
    rcases h with h | h <;> linarith only [h.1,h.2,h0]
  exact ⟨x, ⟨lt_of_le_of_ne hx.1 (Ne.symm ha), lt_of_le_of_ne hx.2 hb⟩, h0⟩

private theorem cubic_root_is_eig (x : ℝ) (hx : cubic.eval x = 0) :
    ∃ i : Fin 3, eig i = x := by
  rw [← gram_charpoly, gram_psd.isHermitian.charpoly_eq] at hx
  simp only [Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C] at hx
  obtain ⟨i,_,hi⟩ := Finset.prod_eq_zero_iff.mp hx
  exact ⟨i, (sub_eq_zero.mp hi).symm⟩

def lo : Fin 3 → ℝ := ![381,522,5002]
def hi : Fin 3 → ℝ := ![382,523,5003]

private theorem exists_eig_in_bracket (j : Fin 3) :
    ∃ i : Fin 3, (lo j)^2 < eig i ∧ eig i < (hi j)^2 := by
  have hb : (lo j)^2 < (hi j)^2 := by fin_cases j <;> norm_num [lo,hi]
  have hs : (cubic.eval ((lo j)^2) < 0 ∧ 0 < cubic.eval ((hi j)^2)) ∨
      (cubic.eval ((hi j)^2) < 0 ∧ 0 < cubic.eval ((lo j)^2)) := by
    fin_cases j <;> norm_num [cubic,lo,hi]
  obtain ⟨x,hx,hroot⟩ := bracket_root cubic.eval cubic.continuous _ _ hb hs
  obtain ⟨i,rfl⟩ := cubic_root_is_eig x hroot
  exact ⟨i,hx.1,hx.2⟩

/-- All three eigenvalues are used exactly once in the disjoint intervals. -/
theorem eig_brackets :
    ∃ e : Equiv.Perm (Fin 3), ∀ i : Fin 3, (lo i)^2 < eig (e i) ∧ eig (e i) < (hi i)^2 := by
  classical
  let f (i : Fin 3) := Classical.choose (exists_eig_in_bracket i)
  have hf (i : Fin 3) := Classical.choose_spec (exists_eig_in_bracket i)
  have hdis (i j : Fin 3) (hne : i ≠ j) (x : ℝ)
      (h₁ : (lo i)^2 < x ∧ x < (hi i)^2)
      (h₂ : (lo j)^2 < x ∧ x < (hi j)^2) : False := by
    fin_cases i <;> fin_cases j
    all_goals first | exact hne rfl | (norm_num [lo,hi] at h₁ h₂; linarith)
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hn
    have h₁ : (lo i)^2 < eig (f i) ∧ eig (f i) < (hi i)^2 := hf i
    have h₂ : (lo j)^2 < eig (f j) ∧ eig (f j) < (hi j)^2 := hf j
    rw [hij] at h₁
    exact hdis i j hn _ h₁ h₂
  exact ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj),hf⟩

theorem eig_trace : (∑ i : Fin 3, eig i) = 25441029 := by
  have h : gramR.trace = ∑ i : Fin 3, eig i := by
    simpa only [eig, RCLike.ofReal_real_eq_id, id_eq] using
      gram_psd.isHermitian.trace_eq_sum_eigenvalues
  rw [← h]
  norm_num [gramR, gram_entries, Matrix.trace, Fin.sum_univ_three, gramData]

end DesideQutrit
