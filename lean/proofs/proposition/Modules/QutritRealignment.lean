import QutritWitness

open Matrix
open scoped Matrix

namespace DesideQutrit

def alignNum : Matrix Ix Ix ℤ := fun x y =>
  if x.1 = x.2 ∧ y.1 = y.2 then blockZ x.1 y.1
  else if x = y then 100 else 0

def alignQ : Matrix Ix Ix ℚ := fun x y => (alignNum x y : ℚ) / 6247

theorem align_witness : DesideKalaCerf.realign witness = alignQ.map (Rat.castHom ℂ) := by
  have h : (fun x y : Ix => witnessQ (x.1,y.1) (x.2,y.2)) = alignQ := by
    funext x y
    obtain ⟨i,j⟩ := x
    revert y
    fin_cases i <;> fin_cases j <;> decide +kernel
  apply Matrix.ext
  intro x y
  exact congrArg (fun Q : Matrix Ix Ix ℚ => (Q x y : ℂ)) h

theorem weak_of_rat (n : ℕ) :
    DesideKalaCerf.weakMoment witness n = ((alignQ ^ n).trace : ℝ) := by
  unfold DesideKalaCerf.weakMoment
  rw [align_witness]
  change ((RingHom.mapMatrix (Rat.castHom ℂ) alignQ ^ n).trace).re = _
  rw [← map_pow]
  change ((alignQ ^ n).map (Rat.castHom ℂ)).trace.re = _
  rw [trace_map_rat, Complex.ratCast_re]

private theorem weak_num_pow_three :
    ∀ a : Fin 3, ∑ b : Fin 3, (alignQ ^ 3) (a,b) (a,b) =
      (![1009001000,1009001000,1009001000] a : ℚ) / 6247^3 := by
  intro a
  fin_cases a <;> decide +kernel

theorem weak_moments :
    DesideKalaCerf.weakMoment witness 1 = 900/6247 ∧
    DesideKalaCerf.weakMoment witness 2 = 150000/6247^2 ∧
    DesideKalaCerf.weakMoment witness 3 = 3027003000/6247^3 := by
  have h₁ : (alignQ ^ 1).trace = 900/6247 := by decide +kernel
  have h₂ : (alignQ ^ 2).trace = 150000/6247^2 := by decide +kernel
  have h₃ : (alignQ ^ 3).trace = 3027003000/6247^3 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    calc
      _ = ∑ a : Fin 3, (![1009001000,1009001000,1009001000] a : ℚ) / 6247^3 :=
        Finset.sum_congr rfl fun a _ => weak_num_pow_three a
      _ = _ := by norm_num [Fin.sum_univ_three]
  simp only [weak_of_rat, h₁, h₂, h₃]
  norm_num

private def indexMap : Fin 3 ⊕ Fin 6 → Ix :=
  Sum.elim (fun i => (i,i)) (fun i => ![(0,1),(0,2),(1,0),(1,2),(2,0),(2,1)] i)

noncomputable def blockIndex : Fin 3 ⊕ Fin 6 ≃ Ix := Equiv.ofBijective indexMap (by decide +kernel)

theorem block_realign_num :
    Matrix.reindex blockIndex.symm blockIndex.symm alignNum =
      Matrix.fromBlocks blockZ 0 0 (Matrix.diagonal fun _ : Fin 6 => (100 : ℤ)) := by
  ext x y
  revert y
  rcases x with i | i <;> fin_cases i <;> decide +kernel

end DesideQutrit
