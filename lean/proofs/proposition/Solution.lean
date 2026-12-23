import Target
import DesideMoments

/-- The attributed dimension-four PPT witness refutes the frozen (D17) claim. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  obtain ⟨hρ, htrace, hppt⟩ := Deside0654.witness_ppt
  exact (not_lt_of_ge (h 4 (by decide) Deside0654.witness hρ htrace hppt))
    Deside0654.violation
