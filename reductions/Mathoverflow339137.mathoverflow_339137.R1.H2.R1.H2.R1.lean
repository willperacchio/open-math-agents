import OMAReductions.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1

/-!
# The first fractional degree of an unfair factorization

The first fractional coefficients of the two normalized factors occur at
the same degree and add to one. Every interior convolution contribution at
that degree vanishes. This reduces the remaining nonsymmetric, sparse case
to fractional degree one and fractional degrees strictly above one.
-/

namespace OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1

open Polynomial Finset Mathoverflow339137
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1
open OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1 (coeff_split)

private lemma first_fractional {P Q : ℝ[X]} {r : ℕ}
    (hp : ∀ n, 0 ≤ P.coeff n) (hq : ∀ n, 0 ≤ Q.coeff n)
    (hp0 : P.coeff 0 = 1) (hq0 : Q.coeff 0 = 1) (hr : r ≠ 0)
    (hR : ∀ n, (P * Q).coeff n = 0 ∨ (P * Q).coeff n = 1)
    (hprev : ∀ i < r, (P.coeff i = 0 ∨ P.coeff i = 1) ∧
      (Q.coeff i = 0 ∨ Q.coeff i = 1))
    (hfrac : (0 < P.coeff r ∧ P.coeff r < 1) ∨ (0 < Q.coeff r ∧ Q.coeff r < 1)) :
    0 < P.coeff r ∧ P.coeff r < 1 ∧ 0 < Q.coeff r ∧ Q.coeff r < 1 ∧
      P.coeff r + Q.coeff r = 1 ∧
      ∀ i j : ℕ, 0 < i → 0 < j → i + j = r → P.coeff i * Q.coeff j = 0 := by
  classical
  let inner := ((antidiagonal r).erase (0, r)).erase (r, 0)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∑ ij ∈ inner, P.coeff ij.1 * Q.coeff ij.2 = m := by
    apply sum_nat
    intro ij hij
    have hout := Finset.mem_erase.mp hij
    have hin := Finset.mem_erase.mp hout.2
    have hsum := mem_antidiagonal.mp hin.2
    have hpos1 : 0 < ij.1 := by
      by_contra! h
      exact hin.1 (Prod.ext (by omega) (by omega))
    have hpos2 : 0 < ij.2 := by
      by_contra! h
      exact hout.1 (Prod.ext (by omega) (by omega))
    rcases (hprev ij.1 (by omega)).1 with hp1 | hp1 <;>
      rcases (hprev ij.2 (by omega)).2 with hq1 | hq1
    · exact ⟨0, by simp [hp1, hq1]⟩
    · exact ⟨0, by simp [hp1, hq1]⟩
    · exact ⟨0, by simp [hp1, hq1]⟩
    · exact ⟨1, by simp [hp1, hq1]⟩
  have hprod := coeff_split P Q hr
  change (P * Q).coeff r = P.coeff 0 * Q.coeff r + P.coeff r * Q.coeff 0 +
    ∑ ij ∈ inner, P.coeff ij.1 * Q.coeff ij.2 at hprod
  rw [hp0, hq0, one_mul, mul_one, hm] at hprod
  have hpos : 0 < P.coeff r + Q.coeff r := by
    rcases hfrac with h | h
    · exact add_pos_of_pos_of_nonneg h.1 (hq r)
    · exact add_pos_of_nonneg_of_pos (hp r) h.1
  have hproduct_one : (P * Q).coeff r = 1 := by
    rcases hR r with hz | hone
    · have hmpos : 0 ≤ (m : ℝ) := by positivity
      linarith
    · exact hone
  have hmzero : m = 0 := by
    by_contra! hmne
    have hmone : (1 : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast Nat.pos_of_ne_zero hmne
    linarith
  have hsum : P.coeff r + Q.coeff r = 1 := by
    rw [hmzero, Nat.cast_zero, add_zero] at hprod
    linarith
  refine ⟨?_, ?_, ?_, ?_, hsum, ?_⟩
  · rcases hfrac with h | h <;> linarith [h.1, h.2]
  · rcases hfrac with h | h <;> linarith [h.1, h.2]
  · rcases hfrac with h | h <;> linarith [h.1, h.2]
  · rcases hfrac with h | h <;> linarith [h.1, h.2]
  · intro i j hi hj hij
    have hmem : (i, j) ∈ inner := by
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, mem_antidiagonal.mpr hij⟩⟩
      · intro h
        have := congrArg Prod.snd h
        simp only at this
        omega
      · intro h
        have := congrArg Prod.fst h
        simp only at this
        omega
    have hle := Finset.single_le_sum
      (f := fun ij : ℕ × ℕ => P.coeff ij.1 * Q.coeff ij.2)
      (fun ij _ => mul_nonneg (hp _) (hq _)) hmem
    rw [hm, hmzero, Nat.cast_zero] at hle
    exact le_antisymm hle (mul_nonneg (hp i) (hq j))

/-- Exclude pairs whose first fractional coefficients occur at degree one. -/
def H1 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 7 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    0 < P.coeff 1 → P.coeff 1 < 1 → 0 < Q.coeff 1 → Q.coeff 1 < 1 →
    P.coeff 1 + Q.coeff 1 = 1 → False

/-- Exclude a later first fractional coefficient with disjoint convolution contributions. -/
def H2 : Prop :=
  ∀ P Q : ℝ[X], P.Monic → Q.Monic → (∀ n, 0 ≤ P.coeff n) → (∀ n, 0 ≤ Q.coeff n) →
    P.coeff 0 = 1 → Q.coeff 0 = 1 → 7 ≤ P.natDegree → P.natDegree < Q.natDegree →
    IsZeroOne (P * Q) → (∃ k < (P * Q).natDegree, (P * Q).coeff k = 0) →
    P.reverse ≠ P → Q.reverse ≠ Q →
    ∀ r : ℕ, 2 ≤ r → r < P.natDegree →
      (∀ i < r, (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1)) →
      0 < P.coeff r → P.coeff r < 1 → 0 < Q.coeff r → Q.coeff r < 1 →
      P.coeff r + Q.coeff r = 1 →
      (∀ i j : ℕ, 0 < i → 0 < j → i + j = r → P.coeff i * Q.coeff j = 0) → False

theorem main : H1 → H2 → OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1.H2 := by
  intro hfirst hlater P Q hP hQ hp hq hp0 hq0 hdeg horder hproduct hgap hrevP hrevQ
  classical
  by_contra hbadP
  have hx : ∃ r, ¬ (P.coeff r = 0 ∨ P.coeff r = 1) ∨
      ¬ (Q.coeff r = 0 ∨ Q.coeff r = 1) := by
    obtain ⟨r, hr⟩ := not_forall.mp (fun h => hbadP ((isZeroOne_iff P).mpr h))
    exact ⟨r, Or.inl hr⟩
  let r := Nat.find hx
  have hrbad : ¬ (P.coeff r = 0 ∨ P.coeff r = 1) ∨
      ¬ (Q.coeff r = 0 ∨ Q.coeff r = 1) := Nat.find_spec hx
  have hr : r ≠ 0 := by
    intro hz
    simp [hz, hp0, hq0] at hrbad
  have hprev (i : ℕ) (hi : i < r) :
      (P.coeff i = 0 ∨ P.coeff i = 1) ∧ (Q.coeff i = 0 ∨ Q.coeff i = 1) := by
    have hmin := Nat.find_min hx hi
    tauto
  have hR := (isZeroOne_iff (P * Q)).mp hproduct
  have hPmax := coeff_le_one hQ hp hq hR r
  have hQmax := coeff_le_one hP hq hp ((isZeroOne_iff (Q * P)).mp
    (by simpa [mul_comm] using hproduct)) r
  have hfrac : (0 < P.coeff r ∧ P.coeff r < 1) ∨ (0 < Q.coeff r ∧ Q.coeff r < 1) := by
    rcases hrbad with h | h
    · exact Or.inl ⟨lt_of_le_of_ne (hp r) (fun h0 => h (Or.inl h0.symm)),
        lt_of_le_of_ne hPmax (fun h1 => h (Or.inr h1))⟩
    · exact Or.inr ⟨lt_of_le_of_ne (hq r) (fun h0 => h (Or.inl h0.symm)),
        lt_of_le_of_ne hQmax (fun h1 => h (Or.inr h1))⟩
  obtain ⟨hpLo, hpHi, hqLo, hqHi, hsum, hinterior⟩ :=
    first_fractional hp hq hp0 hq0 hr hR hprev hfrac
  have hrdeg : r < P.natDegree := by
    rcases lt_trichotomy r P.natDegree with h | h | h
    · exact h
    · rw [h, hP.coeff_natDegree] at hpHi
      exact (lt_irrefl _ hpHi).elim
    · rw [coeff_eq_zero_of_natDegree_lt h] at hpLo
      exact (lt_irrefl _ hpLo).elim
  by_cases hr1 : r = 1
  · exact hfirst P Q hP hQ hp hq hp0 hq0 hdeg horder hproduct hgap hrevP hrevQ
      (by simpa only [hr1] using hpLo) (by simpa only [hr1] using hpHi)
      (by simpa only [hr1] using hqLo) (by simpa only [hr1] using hqHi)
      (by simpa only [hr1] using hsum)
  · exact hlater P Q hP hQ hp hq hp0 hq0 hdeg horder hproduct hgap hrevP hrevQ
      r (by omega) hrdeg hprev hpLo hpHi hqLo hqHi hsum hinterior

end OMA.R_Mathoverflow339137_mathoverflow_339137_R1_H2_R1_H2_R1
