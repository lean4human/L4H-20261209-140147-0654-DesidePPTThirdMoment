import Target

/- Copyright 2026 The Omega Institute.
   Adapted from TrureTuring 8772142b03ed2c4a4fa739221198d4fb17e58ac8.
   SPDX-License-Identifier: Apache-2.0
   Modified for the frozen Mathlib-only 0654 target and strict default limits. -/

open Matrix Polynomial
open scoped ComplexOrder

namespace Deside0654

theorem spectral_sum_eq_of_charpoly_prod
    {k : Type*} [Fintype k] [DecidableEq k] {A : Matrix k k ℂ} (hA : A.IsHermitian)
    (d : k → ℝ) (g : ℝ → ℝ)
    (h : A.charpoly = ∏ c, (X - C ((RCLike.ofReal (d c)) : ℂ))) :
    ∑ c, g (hA.eigenvalues c) = ∑ c, g (d c) := by
  have hroots1 : A.charpoly.roots
      = Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val :=
    hA.roots_charpoly_eq_eigenvalues
  have hroots2 : A.charpoly.roots
      = Multiset.map (fun c => (RCLike.ofReal (d c) : ℂ)) Finset.univ.val := by
    rw [h, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp
  have hmap : Multiset.map (RCLike.ofReal ∘ hA.eigenvalues) Finset.univ.val
      = Multiset.map (fun c => (RCLike.ofReal (d c) : ℂ)) Finset.univ.val := by
    rw [← hroots1, hroots2]
  have hcongr := congrArg (fun s => (Multiset.map (fun z : ℂ => g (RCLike.re z)) s).sum) hmap
  simp only [Multiset.map_map, Function.comp_apply, RCLike.ofReal_re] at hcongr
  rw [Finset.sum, Finset.sum]
  exact hcongr


end Deside0654
