-- trureturing-ref: 5f1bb01d92f79c036c93b564d2a7931573620ef4
import Target
import D5.S0.Certificates.SelfInterestConventionDeviationGain

open D5.S0.Certificates.SelfInterestConventionDeviationGain
  (witnessSubtractions witness_values both_deviations_profitable)
open SubtractionTieBreaking (outcome AvF FvA AvA)

set_option maxRecDepth 100000 in
private theorem target_witness_values :
    outcome witnessSubtractions AvF 122 = (64, 57) ∧
    outcome witnessSubtractions AvA 122 = (64, 58) ∧
    outcome witnessSubtractions FvA 172 = (107, 64) ∧
    outcome witnessSubtractions AvA 172 = (108, 64) := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro noGain
  have nonempty : witnessSubtractions ≠ [] := by decide
  have positive : ∀ step ∈ witnessSubtractions, 0 < step := by
    intro step member
    simp [witnessSubtractions] at member
    omega
  have distinct : witnessSubtractions.Nodup := by decide
  have secondPlayerBound := (noGain witnessSubtractions nonempty positive distinct 122).1
  have firstPlayerBound := (noGain witnessSubtractions nonempty positive distinct 172).2
  obtain ⟨targetAvF, targetAvA122, targetFvA, targetAvA172⟩ := target_witness_values
  rw [targetAvF, targetAvA122] at secondPlayerBound
  rw [targetFvA, targetAvA172] at firstPlayerBound

  obtain ⟨upstreamAvF, upstreamAvA122, upstreamFvA, upstreamAvA172⟩ := witness_values
  obtain ⟨secondPlayerGain, firstPlayerGain⟩ := both_deviations_profitable
  rw [upstreamAvF, upstreamAvA122] at secondPlayerGain
  rw [upstreamFvA, upstreamAvA172] at firstPlayerGain
  exact (Nat.not_le_of_gt (Nat.add_lt_add secondPlayerGain firstPlayerGain))
    (Nat.add_le_add secondPlayerBound firstPlayerBound)
