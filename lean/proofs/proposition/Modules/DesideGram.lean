import DesideWeak
import DesideSpectral

/- Copyright 2026 The Omega Institute.
   Adapted from TrureTuring 8772142b03ed2c4a4fa739221198d4fb17e58ac8.
   SPDX-License-Identifier: Apache-2.0
   Modified for the frozen Mathlib-only 0654 target and strict default limits. -/

open Matrix Polynomial
open scoped ComplexOrder

namespace Deside0654

-- The qutrit diagonal sector has Gram numerator 7 I + 14 J.
def gramQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  let a : ℚ :=
    if x = y then
      if x = (0, 0) then 189 ^ 2
      else if x.1 = 0 ∨ x.2 = 0 then 0
      else if x.1 = x.2 then 21 else 4
    else if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ 0 ∧ y.1 ≠ 0 then 14 else 0
  a / 210 ^ 2

def eigenQ (x : Fin 4 × Fin 4) : ℚ :=
  let a : ℚ :=
    if x = (0, 0) then 189 ^ 2
    else if x.1 = 0 ∨ x.2 = 0 then 0
    else if x = (1, 1) then 49
    else if x.1 = x.2 then 7 else 4
  a / 210 ^ 2

-- The three non-coordinate columns are (1,1,1), (1,-1,0), (1,1,-2).
def eigenbasis : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  if y = (1, 1) then if x.1 = x.2 ∧ x.1 ≠ 0 then 1 else 0
  else if y = (2, 2) then if x = (1, 1) then 1 else if x = (2, 2) then -1 else 0
  else if y = (3, 3) then
    if x = (1, 1) ∨ x = (2, 2) then 1 else if x = (3, 3) then -2 else 0
  else if x = y then 1 else 0

def eigenbasisInverse : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  eigenbasis y x / (if x = (1, 1) then 3 else if x = (2, 2) then 2
    else if x = (3, 3) then 6 else 1)

theorem gram_entries : realignQ * realignQᵀ = gramQ := by
  ext x y
  obtain ⟨a, b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem eigenbasis_right_inverse : eigenbasis * eigenbasisInverse = 1 := by
  ext x y
  obtain ⟨a, b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem eigenbasis_left_inverse : eigenbasisInverse * eigenbasis = 1 := by
  ext x y
  obtain ⟨a, b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem gram_times_eigenbasis : gramQ * eigenbasis = eigenbasis * diagonal eigenQ := by
  ext x y
  obtain ⟨a, b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem gram_charpoly :
    (DesideKalaCerf.realign witness * (DesideKalaCerf.realign witness)ᴴ).charpoly =
      ∏ x : Fin 4 × Fin 4, (X - C ((eigenQ x : ℝ) : ℂ)) := by
  have hGram := gram_entries
  have hRightInverse := eigenbasis_right_inverse
  have hLeftInverse := eigenbasis_left_inverse
  have hEigen := gram_times_eigenbasis
  have hSimilarity : gramQ = eigenbasis * (diagonal eigenQ * eigenbasisInverse) := by
    rw [← Matrix.mul_assoc, ← hEigen, Matrix.mul_assoc _ eigenbasis eigenbasisInverse,
      hRightInverse, Matrix.mul_one]
  have hPoly : gramQ.charpoly = ∏ x : Fin 4 × Fin 4, (X - C (eigenQ x)) := by
    rw [hSimilarity, charpoly_mul_comm, Matrix.mul_assoc, hLeftInverse,
      Matrix.mul_one, charpoly_diagonal]
  rw [realign_witness, cast_transpose, ← Matrix.map_mul, hGram, Matrix.charpoly_map, hPoly,
    Polynomial.map_prod]
  simp


end Deside0654
