-- trureturing-ref: 0bfd2147cbda680ea2e9b4872abf86ad8ca7d1e5
import Target
import D5.S3.Quantum.Entanglement.Witness.DesidePPTThirdMoment

open D5.S3.Quantum.Entanglement.Witness
open D5.S3.Quantum.Entanglement.AbsolutePPT

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  simpa only [wishpool_target_prop, DesideKalaCerf.criterion, DesideKalaCerf.singularMoment,
    DesideKalaCerf.weakMoment, DesideKalaCerf.realign, DesideKalaCerf.partialTranspose,
    DesidePPTThirdMoment.claim, DesidePPTThirdMoment.criterion, DesidePPTThirdMoment.singularMoment,
    DesidePPTThirdMoment.weakMoment, RealignmentSchurBound.singularVector_eq_sqrt_rowGram,
    RealignmentSchurBound.realign, Bipartite.partialTranspose] using DesidePPTThirdMoment.result
