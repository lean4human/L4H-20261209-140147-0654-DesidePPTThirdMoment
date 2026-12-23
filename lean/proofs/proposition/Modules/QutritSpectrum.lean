import QutritRealignment
import QutritBrackets
import DesideSpectral

open Matrix Polynomial
open scoped Matrix ComplexOrder

namespace DesideQutrit

def gramNum : Matrix Ix Ix ℤ := alignNum * alignNumᵀ

private theorem gram_num_entry : Matrix.reindex blockIndex.symm blockIndex.symm gramNum =
    Matrix.fromBlocks gramZ 0 0 (Matrix.diagonal fun _ : Fin 6 => (10000 : ℤ)) := by
  ext x y
  revert y
  rcases x with i | i <;> fin_cases i <;> decide +kernel

noncomputable def normalizedBlock : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 6247^2 : ℝ) • gramR

noncomputable def normEval (s : Fin 3 ⊕ Fin 6) : ℝ :=
  Sum.elim (fun i => eig i / 6247^2) (fun _ => 10000 / 6247^2) s

private theorem normalized_block_charpoly :
    normalizedBlock.charpoly = ∏ i : Fin 3, (X - C (eig i / 6247^2)) := by
  let U := (gram_psd.isHermitian.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hU : gramR = U * Matrix.diagonal eig * star U := by
    change gramR = U * Matrix.diagonal (fun i => gram_psd.isHermitian.eigenvalues i) * star U
    simpa only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.id_comp] using
      gram_psd.isHermitian.spectral_theorem
  have hD : normalizedBlock =
      U * Matrix.diagonal (fun i => eig i / 6247^2) * star U := by
    unfold normalizedBlock
    have hdiag : (1 / 6247^2 : ℝ) • Matrix.diagonal eig =
        Matrix.diagonal (fun i => eig i / 6247^2) := by
      ext i j
      by_cases hij : i=j
      · subst j
        simp [div_eq_mul_inv, mul_comm]
      · simp [hij]
    calc
      _ = (1 / 6247^2 : ℝ) • (U * Matrix.diagonal eig * star U) := congrArg _ hU
      _ = (U * ((1 / 6247^2 : ℝ) • Matrix.diagonal eig)) * star U := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = _ := by rw [hdiag]
  rw [hD, Matrix.charpoly_mul_comm _ (star U), ← Matrix.mul_assoc]
  have hunit : star U * U = 1 :=
    Unitary.star_mul_self_of_mem gram_psd.isHermitian.eigenvectorUnitary.property
  rw [hunit, Matrix.one_mul, Matrix.charpoly_diagonal]

private def scaledGramQ : Matrix Ix Ix ℚ := fun i j => (gramNum i j : ℚ) / 6247^2

private theorem gram_entries : alignQ * alignQᵀ = scaledGramQ := by
  ext x y
  obtain ⟨a,b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

private theorem cast_transpose (M : Matrix Ix Ix ℚ) :
    (M.map (Rat.castHom ℂ))ᴴ = Mᵀ.map (Rat.castHom ℂ) := by
  ext i j
  change star (M j i : ℂ) = (M j i : ℂ)
  rw [← Complex.ofReal_ratCast]
  simp

private theorem actual_gram_block :
    Matrix.reindex blockIndex.symm blockIndex.symm
      (DesideKalaCerf.realign witness * (DesideKalaCerf.realign witness)ᴴ) =
    Matrix.fromBlocks (normalizedBlock.map Complex.ofRealHom) 0 0
      (Matrix.diagonal fun _ : Fin 6 => ((10000 / 6247^2 : ℝ) : ℂ)) := by
  rw [align_witness, cast_transpose, ← Matrix.map_mul, gram_entries]
  -- Extract the integer block identity before casting and scaling.
  have he (x y : Fin 3 ⊕ Fin 6) :
      gramNum (blockIndex x) (blockIndex y) =
        Matrix.fromBlocks gramZ 0 0 (Matrix.diagonal fun _ : Fin 6 => (10000 : ℤ)) x y := by
    exact congrArg (fun M : Matrix (Fin 3 ⊕ Fin 6) (Fin 3 ⊕ Fin 6) ℤ => M x y) gram_num_entry
  ext x y
  change ((((gramNum (blockIndex x) (blockIndex y) : ℚ) / 6247^2 : ℚ) : ℂ)) = _
  rw [he]
  rcases x with i | i <;> rcases y with j | j
  · simp only [Matrix.fromBlocks_apply₁₁]
    unfold normalizedBlock gramR
    simp only [Matrix.map_apply, smul_eq_mul, Matrix.smul_apply]
    change (((gramZ i j : ℚ) / 6247^2 : ℚ) : ℂ) =
      Complex.ofReal ((1 / 6247^2 : ℝ) * (gramZ i j : ℝ))
    push_cast
    ring
  · norm_num [Matrix.fromBlocks]
  · norm_num [Matrix.fromBlocks]
  · by_cases hij : i=j <;> simp [Matrix.fromBlocks,hij]

theorem actual_gram_charpoly :
    (DesideKalaCerf.realign witness * (DesideKalaCerf.realign witness)ᴴ).charpoly =
      ∏ s : Fin 3 ⊕ Fin 6, (X - C (normEval s : ℂ)) := by
  rw [← Matrix.charpoly_reindex blockIndex.symm, actual_gram_block,
    Matrix.charpoly_fromBlocks_zero₁₂, Matrix.charpoly_map, normalized_block_charpoly,
    Polynomial.map_prod, Matrix.charpoly_diagonal, Fintype.prod_sum_type]
  simp [normEval]

theorem singular_moment_formula (n : ℕ) :
    DesideKalaCerf.singularMoment witness n =
      ∑ s : Fin 3 ⊕ Fin 6, Real.sqrt (normEval s)^n := by
  unfold DesideKalaCerf.singularMoment
  let h := (Matrix.posSemidef_self_mul_conjTranspose (DesideKalaCerf.realign witness)).isHermitian
  let eqv : Fin (Fintype.card Ix) ≃ Ix := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hsum : (∑ i, Real.sqrt (h.eigenvalues₀ i)^n) =
      ∑ x : Ix, Real.sqrt (h.eigenvalues x)^n := by
    change _ = ∑ x : Ix, Real.sqrt (h.eigenvalues₀ (eqv.symm x))^n
    exact (eqv.symm.sum_comp (fun i => Real.sqrt (h.eigenvalues₀ i)^n)).symm
  rw [hsum]
  have hpoly : (DesideKalaCerf.realign witness * (DesideKalaCerf.realign witness)ᴴ).charpoly =
      ∏ x : Ix, (X - C (RCLike.ofReal (normEval (blockIndex.symm x)) : ℂ)) := by
    rw [actual_gram_charpoly]
    exact (blockIndex.symm.prod_comp (fun s => X - C (normEval s : ℂ))).symm
  rw [Deside0654.spectral_sum_eq_of_charpoly_prod h
    (fun x => normEval (blockIndex.symm x)) (fun t => Real.sqrt t ^ n) hpoly]
  exact blockIndex.symm.sum_comp (fun s => Real.sqrt (normEval s)^n)

end DesideQutrit
