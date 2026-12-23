import Target

open Matrix
open scoped Matrix ComplexOrder

namespace DesideQutrit

abbrev Ix := Fin 3 × Fin 3

def blockZ : Matrix (Fin 3) (Fin 3) ℤ :=
  !![100,20,400; 500,100,2; 25,5000,100]

def numerator : Matrix Ix Ix ℚ := fun x y =>
  (if x.1 = x.2 ∧ y.1 = y.2 then 100 else 0) +
    (if x = y ∧ x.1 ≠ x.2 then (blockZ x.1 x.2 : ℚ) else 0)

def ptNumerator : Matrix Ix Ix ℚ := fun x y => numerator (x.1,y.2) (y.1,x.2)

def witnessQ : Matrix Ix Ix ℚ := fun x y => numerator x y / 6247

noncomputable def witness : DesideKalaCerf.BipartiteMatrix 3 :=
  witnessQ.map (Rat.castHom ℂ)

private def e (x z : Ix) : ℚ := if x = z then 1 else 0
private def diagIndicator (x : Ix) : ℚ := if x.1 = x.2 then 1 else 0

-- Each column is followed by a positive weight. All values are rational.
private def physicalColumns : Matrix Ix (Fin 7) ℚ := fun x j =>
  ![diagIndicator x,e x (0,1),e x (1,0),e x (1,2),e x (2,1),e x (2,0),e x (0,2)] j
private def physicalWeight : Fin 7 → ℚ := ![100,20,500,2,5000,25,400]

private def ptColumns : Matrix Ix (Fin 6) ℚ := fun x j =>
  ![e x (0,0),e x (1,1),e x (2,2),e x (0,1)+5*e x (1,0),
    e x (1,2)+50*e x (2,1),e x (2,0)+4*e x (0,2)] j
private def ptWeight : Fin 6 → ℚ := ![100,100,100,20,2,25]

private theorem physical_factor :
    numerator = (physicalColumns * diagonal physicalWeight) * physicalColumnsᵀ := by
  ext x y
  obtain ⟨i,j⟩ := x
  revert y
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem pt_factor : ptNumerator = (ptColumns * diagonal ptWeight) * ptColumnsᵀ := by
  ext x y
  obtain ⟨i,j⟩ := x
  revert y
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem cast_conjTranspose {m n : Type*} (A : Matrix m n ℚ) :
    (A.map (Rat.castHom ℂ))ᴴ = Aᵀ.map (Rat.castHom ℂ) := by
  apply Matrix.ext
  intro i j
  change star (A j i : ℂ) = (A j i : ℂ)
  rw [← Complex.ofReal_ratCast]
  simp

private theorem scaled_factor_psd {m : Type*} [Fintype m] [DecidableEq m]
    (B : Matrix Ix m ℚ) (w : m → ℚ) (M : Matrix Ix Ix ℚ)
    (hw : ∀ j, 0 ≤ w j) (hM : M = (B * diagonal w) * Bᵀ) :
    (Matrix.map (fun x y => M x y / 6247) (Rat.castHom ℂ)).PosSemidef := by
  have hscale : Matrix.map (fun x y => M x y / 6247) (Rat.castHom ℂ) =
      (1 / 6247 : ℝ) • (M.map (Rat.castHom ℂ)) := by
    apply Matrix.ext
    intro i j
    change ((M i j / 6247 : ℚ) : ℂ) = ((1 / 6247 : ℝ) : ℂ) * (M i j : ℂ)
    push_cast
    ring
  have hdiag : (diagonal (fun j => (w j : ℂ))).PosSemidef := by
    apply Matrix.PosSemidef.diagonal
    intro j
    change (0 : ℂ) ≤ (w j : ℂ)
    rw [← Complex.ofReal_ratCast]
    exact Complex.zero_le_real.mpr (by exact_mod_cast hw j)
  rw [hscale, hM, Matrix.map_mul, Matrix.map_mul, Matrix.diagonal_map (map_zero (Rat.castHom ℂ)), ← cast_conjTranspose]
  exact (hdiag.mul_mul_conjTranspose_same _).smul (by norm_num)

theorem trace_map_rat {m : Type*} [Fintype m] (M : Matrix m m ℚ) :
    (M.map (Rat.castHom ℂ)).trace = (M.trace : ℂ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℂ).toAddMonoidHom M).symm

theorem witness_ppt : witness.PosSemidef ∧ witness.trace = 1 ∧
    (DesideKalaCerf.partialTranspose witness).PosSemidef := by
  have htr : witnessQ.trace = 1 := by decide +kernel
  refine ⟨scaled_factor_psd physicalColumns physicalWeight numerator (by decide +kernel)
    physical_factor, ?_, scaled_factor_psd ptColumns ptWeight ptNumerator (by decide +kernel)
    pt_factor⟩
  rw [witness, trace_map_rat, htr, Rat.cast_one]

end DesideQutrit
