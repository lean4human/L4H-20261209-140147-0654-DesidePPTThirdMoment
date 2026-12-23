import DesideWitness

/- Copyright 2026 The Omega Institute.
   Adapted from TrureTuring 8772142b03ed2c4a4fa739221198d4fb17e58ac8.
   SPDX-License-Identifier: Apache-2.0
   Modified for the frozen Mathlib-only 0654 target and strict default limits. -/

open Matrix Polynomial
open scoped ComplexOrder

namespace Deside0654

def realignQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  witnessQ (x.1, y.1) (x.2, y.2)

theorem realign_witness : DesideKalaCerf.realign witness = realignQ.map (Rat.castHom ℂ) := by
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  rfl

theorem weakMoment_witness (n : ℕ) :
    DesideKalaCerf.weakMoment witness n = ((realignQ ^ n).trace : ℝ) := by
  unfold DesideKalaCerf.weakMoment
  rw [realign_witness]
  change ((RingHom.mapMatrix (Rat.castHom ℂ) realignQ ^ n).trace).re = _
  rw [← map_pow]
  change ((realignQ ^ n).map (Rat.castHom ℂ)).trace.re = _
  rw [trace_map_rat, Complex.ratCast_re]

theorem weakMoments :
    DesideKalaCerf.weakMoment witness 1 = 69 / 70 ∧ DesideKalaCerf.weakMoment witness 2 = 11927 / 14700 ∧
      DesideKalaCerf.weakMoment witness 3 = 56264 / 77175 := by
  have h₁ : realignQ.trace = 69 / 70 := by decide +kernel
  have h₂ : (realignQ ^ 2).trace = 11927 / 14700 := by decide +kernel
  have h₃ : (realignQ ^ 3).trace = 56264 / 77175 := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    have h (a : Fin 4) :
        (∑ b : Fin 4, (realignQ ^ 3) (a,b) (a,b)) =
          (![ (189/210 : ℚ)^3, 137/9261000, 137/9261000, 137/9261000] : Fin 4 → ℚ) a := by
      fin_cases a <;> decide +kernel
    calc
      _ = ∑ a : Fin 4,
          (![ (189/210 : ℚ)^3, 137/9261000, 137/9261000, 137/9261000] : Fin 4 → ℚ) a :=
        Finset.sum_congr rfl fun a _ => h a
      _ = _ := by norm_num [Fin.sum_univ_four]
  simp [weakMoment_witness, h₁, h₂, h₃]


end Deside0654
