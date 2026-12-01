import OMAReductions.R_oeis_a369967_R1

/-! Separate numbers coprime to five from multiples of twenty-five in A369967. -/

namespace OMA.R_oeis_a369967_R1_H2_R1

open Filter OMA.S_oeis_a369967

private lemma dvd_summand_of_ne_five {n p : ℕ} (h5 : 5 ∣ n) (hp : p ∈ n.primeFactors)
    (hne : p ≠ 5) : 5 ∣ (n / p) * n.factorization p := by
  have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hcop : Nat.Coprime p 5 := by
    apply hprime.coprime_iff_not_dvd.mpr
    intro hd
    rcases (Nat.dvd_prime (by decide : (5 : ℕ).Prime)).mp hd with h | h
    · exact hprime.ne_one h
    · exact hne h
  exact dvd_mul_of_dvd_left ((Nat.dvd_div_iff_mul_dvd hpd).mpr
    (hcop.mul_dvd_of_dvd_of_dvd hpd h5)) _

private lemma dvd_deriv_iff_five_term {n : ℕ} (hn : n ≠ 0) (h5 : 5 ∣ n) :
    5 ∣ arithDeriv n ↔ 5 ∣ (n / 5) * n.factorization 5 := by
  have hmem : 5 ∈ n.primeFactors := (by decide : (5 : ℕ).Prime).mem_primeFactors h5 hn
  have hrest : 5 ∣ ∑ p ∈ n.primeFactors.erase 5, (n / p) * n.factorization p := by
    apply Finset.dvd_sum
    intro p hp
    exact dvd_summand_of_ne_five h5 (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1
  unfold arithDeriv
  rw [← n.primeFactors.sum_erase_add (fun p => (n / p) * n.factorization p) hmem]
  exact (Nat.dvd_add_iff_right hrest).symm

private theorem dvd_deriv_iff_square_dvd {n : ℕ} (h5 : 5 ∣ n) :
    5 ∣ arithDeriv n ↔ 25 ∣ n := by
  obtain ⟨m, rfl⟩ := h5
  rcases eq_or_ne m 0 with rfl | hm
  · simp [arithDeriv]
  rw [dvd_deriv_iff_five_term (by positivity) (dvd_mul_right _ _)]
  have hdiv : 5 * m / 5 = m := by simp
  rw [hdiv]
  have h25 : 25 ∣ 5 * m ↔ 5 ∣ m := by
    change 5 * 5 ∣ 5 * m ↔ 5 ∣ m
    exact Nat.mul_dvd_mul_iff_left (by decide)
  rw [h25]
  by_cases hm5 : 5 ∣ m
  · simp [hm5, dvd_mul_of_dvd_left hm5]
  · have hfac : (5 * m).factorization 5 = 1 := by
      rw [Nat.factorization_mul (by decide : (5 : ℕ) ≠ 0) hm, Finsupp.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hm5]
      norm_num [Nat.Prime.factorization (by decide : (5 : ℕ).Prime)]
    simp [hfac]

private lemma event_integer_bound (count : ℕ → ℕ)
    (ht : Tendsto (fun N : ℕ => (count N : ℝ) / (N : ℝ)) atTop (nhds (1 / 5))) :
    ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |5 * (count N : ℤ) - (N : ℤ)| < 5 * (N : ℤ) := by
  intro k
  have hk : 0 < (k : ℝ) + 1 := by positivity
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp ht (1 / ((k : ℝ) + 1)) (by positivity)
  refine ⟨max M 1, fun N hN => ?_⟩
  have hnpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hden : (0 : ℝ) < 5 * N := by positivity
  have hh := hM N ((le_max_left _ _).trans hN)
  rw [Real.dist_eq, show (count N : ℝ) / N - 1 / 5 =
    (5 * (count N : ℝ) - N) / (5 * N) by field_simp [hnpos.ne'],
    abs_div, abs_of_pos hden] at hh
  have hb := (div_lt_div_iff₀ hden hk).mp hh
  rw [one_mul, mul_comm _ ((k : ℝ) + 1)] at hb
  exact_mod_cast hb

/-- The density of inputs coprime to five whose derivative is divisible by five. -/
def H1 : Prop :=
  Tendsto (fun N : ℕ =>
    ((∑ n ∈ Finset.range N, if ¬ 5 ∣ n ∧ 5 ∣ arithDeriv n then 1 else 0 : ℕ) : ℝ) / (N : ℝ))
    atTop (nhds (4 / 25))

/-- The density of the elementary contribution from multiples of twenty-five. -/
def H2 : Prop :=
  Tendsto (fun N : ℕ =>
    ((∑ n ∈ Finset.range N, if 25 ∣ n then 1 else 0 : ℕ) : ℝ) / (N : ℝ))
    atTop (nhds (1 / 25))

theorem main : H1 → H2 → OMA.R_oeis_a369967_R1.H2 := by
  intro hu hm
  unfold H1 at hu
  unfold H2 at hm
  have hsplit (n : ℕ) : a n = (if ¬ 5 ∣ n ∧ 5 ∣ arithDeriv n then 1 else 0) +
      (if 25 ∣ n then 1 else 0) := by
    by_cases h5 : 5 ∣ n
    · simp [a, h5, dvd_deriv_iff_square_dvd h5]
    · have h25 : ¬ 25 ∣ n := fun h => h5 ((by decide : 5 ∣ 25).trans h)
      simp [a, h5, h25]
  have ht := hu.add hm
  have hsum : (4 / 25 : ℝ) + 1 / 25 = 1 / 5 := by norm_num
  rw [hsum] at ht
  unfold OMA.R_oeis_a369967_R1.H2
  simp only [one_mul]
  apply event_integer_bound (fun N => ∑ n ∈ Finset.range N, a n)
  have hEq (N : ℕ) : ((∑ n ∈ Finset.range N, a n : ℕ) : ℝ) / (N : ℝ) =
      ((∑ n ∈ Finset.range N, if ¬ 5 ∣ n ∧ 5 ∣ arithDeriv n then 1 else 0 : ℕ) : ℝ) / (N : ℝ) +
      ((∑ n ∈ Finset.range N, if 25 ∣ n then 1 else 0 : ℕ) : ℝ) / (N : ℝ) := by
    simp only [hsplit, Finset.sum_add_distrib, Nat.cast_add, add_div]
  simpa only [hEq, Pi.add_apply] using ht

end OMA.R_oeis_a369967_R1_H2_R1
