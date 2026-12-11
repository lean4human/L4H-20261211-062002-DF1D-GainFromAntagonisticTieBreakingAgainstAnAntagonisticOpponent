-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S0.Certificates.SelfInterestConventionDeviationGain

open D5.S0.Certificates.SelfInterestConventionDeviationGain

private theorem outcome_eq_upstream (subtractions : List Nat)
    (convention : SubtractionTieBreaking.Convention) (heap : Nat) :
    SubtractionTieBreaking.outcome subtractions convention heap =
      outcome subtractions convention heap := rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro noGain
  have nonempty : witnessSubtractions ≠ [] := by decide
  have positive : ∀ step ∈ witnessSubtractions, 0 < step := by decide
  have distinct : witnessSubtractions.Nodup := by decide
  have secondPlayerBound : (outcome witnessSubtractions AvA 122).2 ≤
      (outcome witnessSubtractions AvF 122).2 := by
    simpa only [outcome_eq_upstream] using
      (noGain witnessSubtractions nonempty positive distinct 122).1
  exact (Nat.not_le_of_gt both_deviations_profitable.1) secondPlayerBound
