import Target
import QutritGap

/-- A distinct dimension-three PPT witness refutes (D17). -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨ρ, hρ, htrace, hppt, hstrict⟩ := DesideQutrit.qutrit_ppt_violation
  exact (not_lt_of_ge (h 3 (by decide) ρ hρ htrace hppt)) hstrict
