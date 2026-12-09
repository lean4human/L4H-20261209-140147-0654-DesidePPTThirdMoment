import Mathlib

open scoped BigOperators ComplexOrder

abbrev DesideKalaCerf.BipartiteMatrix (d : ℕ) :=
  Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ

/-- Realignment from equation (4), with the two Alice indices as the row. -/
def DesideKalaCerf.realign {d : ℕ} (ρ : DesideKalaCerf.BipartiteMatrix d) :
    DesideKalaCerf.BipartiteMatrix d :=
  fun (i, k) (j, l) => ρ (i, j) (k, l)

/-- Transpose the second factor in the fixed product basis. -/
def DesideKalaCerf.partialTranspose {d : ℕ} (ρ : DesideKalaCerf.BipartiteMatrix d) :
    DesideKalaCerf.BipartiteMatrix d :=
  fun p q => ρ (p.1, q.2) (q.1, p.2)

/-- Sum the nth powers of the singular values, obtained from the row Gram spectrum. -/
noncomputable def DesideKalaCerf.singularMoment {d : ℕ} (ρ : DesideKalaCerf.BipartiteMatrix d)
    (n : ℕ) : ℝ :=
  let A := DesideKalaCerf.realign ρ
  let h := (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  ∑ i : Fin (Fintype.card (Fin d × Fin d)), Real.sqrt (h.eigenvalues₀ i) ^ n

/-- The real part of the trace of the nth power of the realigned matrix. -/
noncomputable def DesideKalaCerf.weakMoment {d : ℕ} (ρ : DesideKalaCerf.BipartiteMatrix d)
    (n : ℕ) : ℝ :=
  (Matrix.trace (DesideKalaCerf.realign ρ ^ n)).re

/-- The left-hand side of equation (D17). -/
noncomputable def DesideKalaCerf.criterion {d : ℕ} (ρ : DesideKalaCerf.BipartiteMatrix d) : ℝ :=
  let r := DesideKalaCerf.singularMoment ρ
  let w := DesideKalaCerf.weakMoment ρ
  3 * r 1 * r 2 - 2 * r 3 + |w 1 ^ 3 - 3 * w 1 * w 2 + 2 * w 3|

/-- Does the bound (D17) hold for all PPT density matrices in equal finite local dimensions? -/
def wishpool_target_prop : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (ρ : DesideKalaCerf.BipartiteMatrix d),
    ρ.PosSemidef → ρ.trace = 1 → (DesideKalaCerf.partialTranspose ρ).PosSemidef →
      DesideKalaCerf.criterion ρ ≤ 1
