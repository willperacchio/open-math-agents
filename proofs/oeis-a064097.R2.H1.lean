import OMAReductions.R_oeis_a064097_R2

-- At the first prime the inductive bound on smaller inputs is vacuous.
-- The prime recurrence alone allows a(n) = n + 1.
theorem OMA.disproof : ¬ (OMA.R_oeis_a064097_R2.H1) := by
  intro h
  have claimed := h (fun n => n + 1) (by
    intro p hp
    have := hp.two_le
    omega) 2 Nat.prime_two (by
    intro m hm hlt
    omega)
  change (3 : ℝ) < 5 / 2 * Real.log 2 at claimed
  have upper := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith
