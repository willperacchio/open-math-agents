import OMAReductions.R_oeis_a261525_R1

-- Entry i starts an interval of length 2(i + 2) with prime endpoints.
private def startPrime (i : ℕ) : ℕ :=
  [3, 5, 23, 19, 47, 83, 211, 109, 317, 619, 199, 1373, 1123, 1627,
   4751, 2557, 3413, 4289, 1321, 2161, 2477][i]?.getD 0

-- Below 71², a composite number has a factor from 2 through 70.
private def primeTest (p : ℕ) : Bool :=
  if 71 * 71 ≤ p then decide p.Prime else
    decide (2 ≤ p ∧ ∀ d : Fin 71, 2 ≤ d.val → d.val < p → ¬d.val ∣ p)

private theorem primeTest_iff (p : ℕ) : primeTest p = true ↔ p.Prime := by
  unfold primeTest
  split
  · simp
  · rename_i h
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨hp, test⟩
      refine Nat.prime_def_le_sqrt.mpr ⟨hp, fun d hd hs => ?_⟩
      exact test ⟨d, lt_of_le_of_lt hs (Nat.sqrt_lt.mpr (Nat.lt_of_not_ge h))⟩ hd
        (lt_of_le_of_lt hs (Nat.sqrt_lt_self hp))
    · intro hp
      exact ⟨hp.two_le, fun d hd hdp => Nat.prime_def_lt'.mp hp |>.2 d hd hdp⟩

-- Counting the left endpoint and omitting the right counts two primes
-- precisely when there is one intervening prime.
set_option maxRecDepth 12000 in
private theorem certificates : ∀ i : Fin 21,
    let p := startPrime i.val
    let d := 2 * (i.val + 2)
    p.Prime ∧ (p + d).Prime ∧ Nat.count (fun j => (p + j).Prime) d = 2 := by
  have checked : ∀ i : Fin 21,
      let p := startPrime i.val
      let d := 2 * (i.val + 2)
      primeTest p = true ∧ primeTest (p + d) = true ∧
        Nat.count (fun j => primeTest (p + j) = true) d = 2 := by decide +kernel
  simpa only [primeTest_iff] using checked

theorem OMA.solution : OMA.R_oeis_a261525_R1.H1 := by
  intro n hn hmax
  let i : Fin 21 := ⟨n - 2, by omega⟩
  let p := startPrime i.val
  have hi : i.val + 2 = n := by dsimp [i]; omega
  obtain ⟨hp, hq, hcount⟩ := certificates i
  change (p + 2 * (i.val + 2)).Prime at hq
  change Nat.count (fun j => (p + j).Prime) (2 * (i.val + 2)) = 2 at hcount
  rw [hi] at hq hcount
  have rank := Nat.count_add Nat.Prime p (2 * n)
  rw [hcount] at rank
  refine ⟨Nat.count Nat.Prime p + 1, by omega, ?_⟩
  change Nat.nth Nat.Prime (Nat.count Nat.Prime p) + 2 * n =
    Nat.nth Nat.Prime (Nat.count Nat.Prime p + 2)
  rw [Nat.nth_count hp, ← rank, Nat.nth_count hq]
