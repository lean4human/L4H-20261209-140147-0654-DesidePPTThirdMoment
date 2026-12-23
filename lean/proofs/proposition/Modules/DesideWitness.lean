import Target

/- Copyright 2026 The Omega Institute.
   Adapted from TrureTuring 8772142b03ed2c4a4fa739221198d4fb17e58ac8.
   SPDX-License-Identifier: Apache-2.0
   Modified for the frozen Mathlib-only 0654 target and strict default limits. -/

open Matrix Polynomial
open scoped ComplexOrder

namespace Deside0654

def cycleEdge (i : Fin 3) : Fin 4 × Fin 4 := ![(1, 2), (2, 3), (3, 1)] i

def numerator : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  (if x = (0, 0) ∧ y = (0, 0) then 189 else 0) +
  (if x.1 = x.2 ∧ y.1 = y.2 ∧ x.1 ≠ 0 ∧ y.1 ≠ 0 then 2 else 0) +
  (if x = y ∧ x ∈ [cycleEdge 0, cycleEdge 1, cycleEdge 2] then 4 else 0) +
  (if x = y ∧ x.swap ∈ [cycleEdge 0, cycleEdge 1, cycleEdge 2] then 1 else 0)

def pptNumerator : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y =>
  numerator (x.1, y.2) (y.1, x.2)

def witnessQ : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ := fun x y => numerator x y / 210

noncomputable def witness : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℂ := witnessQ.map (Rat.castHom ℂ)

def flagColumn (a : ℚ) (x : Fin 4 × Fin 4) : ℚ := if x = (0, 0) then a else 0

def coherentColumn (x : Fin 4 × Fin 4) : ℚ := if x.1 = x.2 ∧ x.1 ≠ 0 then 1 else 0

def edgeColumn (a : ℚ) (x e : Fin 4 × Fin 4) : ℚ := if x = e then a else 0

def pptEdgeColumn (x : Fin 4 × Fin 4) (i : Fin 3) : ℚ :=
  edgeColumn 2 x (cycleEdge i) + edgeColumn 1 x (cycleEdge i).swap

def physicalFactor : Matrix (Fin 4 × Fin 4) (Fin 11) ℚ := fun x j =>
  ![flagColumn 13 x, flagColumn 4 x, flagColumn 2 x, coherentColumn x, coherentColumn x,
    edgeColumn 2 x (cycleEdge 0), edgeColumn 2 x (cycleEdge 1), edgeColumn 2 x (cycleEdge 2),
    edgeColumn 1 x (cycleEdge 0).swap, edgeColumn 1 x (cycleEdge 1).swap,
    edgeColumn 1 x (cycleEdge 2).swap] j

def pptFactor : Matrix (Fin 4 × Fin 4) (Fin 12) ℚ := fun x j =>
  ![flagColumn 13 x, flagColumn 4 x, flagColumn 2 x,
    edgeColumn 1 x (1, 1), edgeColumn 1 x (2, 2), edgeColumn 1 x (3, 3),
    edgeColumn 1 x (1, 1), edgeColumn 1 x (2, 2), edgeColumn 1 x (3, 3),
    pptEdgeColumn x 0, pptEdgeColumn x 1, pptEdgeColumn x 2] j

theorem cast_transpose {m n : Type*} (A : Matrix m n ℚ) :
    (A.map (Rat.castHom ℂ))ᴴ = Aᵀ.map (Rat.castHom ℂ) := by
  apply Matrix.ext
  intro i j
  change star (A j i : ℂ) = (A j i : ℂ)
  rw [← Complex.ofReal_ratCast]
  simp

theorem scaled_gram_posSemidef {m : Type*} [Fintype m]
    (B : Matrix (Fin 4 × Fin 4) m ℚ) (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ)
    (hM : M = B * Bᵀ) :
    (Matrix.map (fun x y => M x y / 210) (Rat.castHom ℂ)).PosSemidef := by
  have hscale : Matrix.map (fun x y => M x y / 210) (Rat.castHom ℂ) =
      (1 / 210 : ℝ) • (M.map (Rat.castHom ℂ)) := by
    apply Matrix.ext
    intro i j
    change ((M i j / 210 : ℚ) : ℂ) = ((1 / 210 : ℝ) : ℂ) * (M i j : ℂ)
    push_cast
    ring
  rw [hscale, hM, Matrix.map_mul, ← cast_transpose]
  exact (Matrix.posSemidef_self_mul_conjTranspose _).smul (by norm_num)

theorem trace_map_rat (M : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℚ) :
    (M.map (Rat.castHom ℂ)).trace = (M.trace : ℂ) :=
  (AddMonoidHom.map_trace (Rat.castHom ℂ).toAddMonoidHom M).symm

theorem physical_gram : numerator = physicalFactor * physicalFactorᵀ := by
  ext x y
  obtain ⟨a, b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem ppt_gram : pptNumerator = pptFactor * pptFactorᵀ := by
  ext x y
  obtain ⟨a, b⟩ := x
  revert y
  fin_cases a <;> fin_cases b <;> decide +kernel

theorem witness_ppt :
    witness.PosSemidef ∧ witness.trace = 1 ∧ (DesideKalaCerf.partialTranspose witness).PosSemidef := by
  have hPhysical := physical_gram
  have hPpt := ppt_gram
  have hTrace : witnessQ.trace = 1 := by decide +kernel
  refine ⟨scaled_gram_posSemidef physicalFactor numerator hPhysical, ?_,
    scaled_gram_posSemidef pptFactor pptNumerator hPpt⟩
  rw [witness, trace_map_rat, hTrace, Rat.cast_one]


end Deside0654
