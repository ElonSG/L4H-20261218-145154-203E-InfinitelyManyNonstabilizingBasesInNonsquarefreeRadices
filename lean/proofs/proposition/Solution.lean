import Target
import Progression

private theorem progression_two_square (r : ℕ) (hr : r ≠ 0)
    (he : padicValNat 2 r = 2) :
    Set.Infinite {a : ℕ | 1 < a ∧ Nat.Coprime r a ∧ ¬ ∃ v, TetrationConstantSpeed r a v} := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let m := ordCompl[2] r
  have hm : 0 < m := Nat.ordCompl_pos 2 hr
  have hre : r = 2 ^ 2 * m := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self r 2).symm
    rw [Nat.factorization_def _ Nat.prime_two, he] at h
    have hm' : m = r / 2 ^ 2 := by
      dsimp [m]
      rw [Nat.factorization_def _ Nat.prime_two, he]
      rfl
    rw [hm']
    exact h
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two hr
  have hm_sqr : 8 ∣ m ^ 2 - 1 :=
    Nat.eight_dvd_sq_sub_one_of_odd (Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hm_odd))
  let f := fun k : ℕ => 1 + 2 * m ^ 2 * (3 + k * 8)
  have hcoef : 0 < 2 * m ^ 2 := Nat.mul_pos (by decide) (pow_pos hm _)
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro x y hxy
    change 1 + 2 * m ^ 2 * (3 + x * 8) = 1 + 2 * m ^ 2 * (3 + y * 8) at hxy
    exact Nat.eq_of_mul_eq_mul_right (by decide) (Nat.add_left_cancel
      (Nat.eq_of_mul_eq_mul_left hcoef (Nat.add_left_cancel hxy)))
  · intro k
    let a := f k
    have ha : 1 < a := by
      change 1 < 1 + 2 * m ^ 2 * (3 + k * 8)
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hcoef (by omega))
    have hminus : a - 1 = 2 * (m ^ 2 * (3 + k * 8)) := by simp [a, f, mul_assoc]
    have hv : padicValNat 2 (a - 1) = 1 := by
      have hrest : ¬2 ∣ m ^ 2 * (3 + k * 8) := by
        intro h
        rcases Nat.prime_two.dvd_mul.mp h with h1 | h2
        · exact hm_odd (Nat.prime_two.dvd_of_dvd_pow h1)
        · omega
      have hpos : m ^ 2 * (3 + k * 8) ≠ 0 :=
        (Nat.mul_pos (pow_pos hm _) (by omega)).ne'
      rw [hminus, padicValNat.mul (by decide) hpos, padicValNat.eq_zero_of_not_dvd hrest,
        add_zero]
      exact padicValNat.self (by decide)
    have hplus : padicValNat 2 (a + 1) = 3 := by
      obtain ⟨t, ht⟩ := hm_sqr
      have hs : m ^ 2 = 1 + 8 * t := by
        have hpos := pow_pos hm 2
        omega
      have hEq : a + 1 = 2 ^ 3 * (1 + 2 * (k + 3 * t + 8 * t * k)) := by
        simp only [a, f, hs]
        ring
      have hnot : ¬2 ∣ 1 + 2 * (k + 3 * t + 8 * t * k) := by omega
      have hpos : 1 + 2 * (k + 3 * t + 8 * t * k) ≠ 0 := by positivity
      rw [hEq, padicValNat.mul (by decide) hpos, padicValNat.prime_pow,
        padicValNat.eq_zero_of_not_dvd hnot, add_zero]
    have hother (q : ℕ) (hq : q.Prime) (hne : q ≠ 2) :
        2 * padicValNat q r ≤ padicValNat q (a - 1) := by
      let : Fact q.Prime := ⟨hq⟩
      have hD : m ^ 2 ∣ a - 1 := by
        rw [hminus]
        exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
      rw [other_valuation242 hr Nat.prime_two hq hne hre, ← padicValNat.pow]
      exact (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ha)).mp
        ((pow_padicValNat_dvd (p := q)).trans hD)
    refine ⟨ha, certificate242 (u := 1) (c := 3) hr ha Nat.prime_two (by decide) he
      (by decide) (by decide) (by decide) ?_ hv.ge hother⟩
    intro b
    have hdiv : 2 ∣ a - 1 := dvd_of_one_le_padicValNat hv.ge
    rw [gap_valuation_two242 ha hdiv, hv, hplus]

theorem wishpool_solution : wishpool_target_prop := by
  intro r hr hns
  have hr0 : r ≠ 0 := by omega
  rw [Nat.squarefree_iff_factorization_le_one hr0] at hns
  push Not at hns
  obtain ⟨p, hpval⟩ := hns
  have hp : p.Prime := by
    by_contra h
    rw [Nat.factorization_eq_zero_of_not_prime _ h] at hpval
    omega
  rw [Nat.factorization_def _ hp] at hpval
  rcases eq_or_ne p 2 with rfl | hp2
  · by_cases h2 : padicValNat 2 r = 2
    · exact progression_two_square r hr0 h2
    · exact progression242 hr0 Nat.prime_two rfl (by decide) (Or.inr ⟨rfl, rfl⟩) (by omega)
  · exact progression242 hr0 hp rfl (by decide) (Or.inl ⟨hp2, rfl⟩) hpval
