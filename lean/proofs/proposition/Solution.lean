import Target

set_option maxRecDepth 100000 in
private theorem witness_values :
    SubtractionTieBreaking.outcome [7, 12, 13, 38, 50] SubtractionTieBreaking.AvF 122 =
      (64, 57) ∧
    SubtractionTieBreaking.outcome [7, 12, 13, 38, 50] SubtractionTieBreaking.AvA 122 =
      (64, 58) := by
  decide +kernel

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hnonempty : ([7, 12, 13, 38, 50] : List Nat) ≠ [] := by decide
  have hpositive : ∀ step ∈ ([7, 12, 13, 38, 50] : List Nat), 0 < step := by decide
  have hnodup : ([7, 12, 13, 38, 50] : List Nat).Nodup := by decide
  have hbound := (h [7, 12, 13, 38, 50] hnonempty hpositive hnodup 122).1
  rw [witness_values.1, witness_values.2] at hbound
  norm_num at hbound
