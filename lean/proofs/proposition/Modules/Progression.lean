import Speed

theorem coprime_from_gap242 {r a : ℕ} (ha : 1 < a)
    (hdiv : ∀ q, q.Prime → q ∣ r → q ∣ a - 1) : Nat.Coprime r a := by
  refine Nat.coprime_of_dvd' fun q hq hqr hqa => ?_
  have hd := Nat.dvd_sub hqa (hdiv q hq hqr)
  simpa only [Nat.sub_sub_self (by omega : 1 ≤ a)] using hd

theorem other_prime_bound242 {r a q : ℕ} (ha : 1 < a) (hq : q.Prime)
    (hv : 2 * padicValNat q r ≤ padicValNat q (a - 1)) (b : ℕ) :
    (2 * (b + 1)) * padicValNat q r ≤ padicValNat q (gap242 a b) := by
  by_cases hz : padicValNat q r = 0
  · simp [hz]
  let : Fact q.Prime := ⟨hq⟩
  have hbase : q ∣ a - 1 := dvd_of_one_le_padicValNat (by omega)
  by_cases heq : q = 2
  · subst q
    have hplus : 1 ≤ padicValNat 2 (a + 1) := by
      apply one_le_padicValNat_of_dvd (by omega)
      obtain ⟨k, hk⟩ := hbase
      exact ⟨k + 1, by omega⟩
    rw [gap_valuation_two242 ha hbase]
    have hs : padicValNat 2 (a - 1) ≤
        padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1 := by omega
    calc
      _ = 2 * padicValNat 2 r + b * (2 * padicValNat 2 r) := by ring
      _ ≤ _ := Nat.add_le_add hv (Nat.mul_le_mul_left _ (hv.trans hs))
  · rw [gap_valuation_odd242 ha (hq.odd_of_ne_two heq) hbase]
    simpa only [mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (b + 1) hv

theorem certificate242 {r a p e u c : ℕ} (hr : r ≠ 0) (ha : 1 < a)
    (hp : p.Prime) (he : 0 < e) (her : padicValNat p r = e)
    (hnd : ¬ e ∣ c) (hu : u ≤ 2 * e) (hc : c ≤ 2 * e)
    (hval : ∀ b, padicValNat p (gap242 a b) = u + b * c)
    (hbase : 1 ≤ padicValNat p (a - 1))
    (hother : ∀ q, q.Prime → q ≠ p →
      2 * padicValNat q r ≤ padicValNat q (a - 1)) :
    Nat.Coprime r a ∧ ¬ ∃ v, TetrationConstantSpeed r a v := by
  constructor
  · apply coprime_from_gap242 ha
    intro q hq hqr
    let : Fact q.Prime := ⟨hq⟩
    apply dvd_of_one_le_padicValNat
    rcases eq_or_ne q p with rfl | hne
    · exact hbase
    · have h := one_le_padicValNat_of_dvd hr hqr
      have hl := hother q hq hne
      omega
  · apply nonconstant_of_digits242 he hnd
    apply stable_digits242 hr ha hp he her hval
    intro b q hq hne
    have hle : (u + b * c) / e ≤ 2 * (b + 1) := by
      apply Nat.div_le_of_le_mul
      calc
        u + b * c ≤ 2 * e + b * (2 * e) := Nat.add_le_add hu (Nat.mul_le_mul_left _ hc)
        _ = e * (2 * (b + 1)) := by ring
    exact (Nat.mul_le_mul_right _ hle).trans (other_prime_bound242 ha hq (hother q hq hne) b)

theorem other_valuation242 {r p q m k : ℕ} (hr : r ≠ 0) (hp : p.Prime) (hq : q.Prime)
    (hne : q ≠ p) (heq : r = p ^ k * m) :
    padicValNat q r = padicValNat q m := by
  let : Fact q.Prime := ⟨hq⟩
  have hm : m ≠ 0 := by intro h; exact hr (by simp [heq, h])
  have hd : ¬ q ∣ p := fun h => hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  rw [heq, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hm, padicValNat.pow,
    padicValNat.eq_zero_of_not_dvd hd, mul_zero, zero_add]

theorem progression242 {r p e w : ℕ} (hr : r ≠ 0) (hp : p.Prime)
    (he : padicValNat p r = e) (hw : 0 < w) (hmix : (p ≠ 2 ∧ w = 1) ∨ (p = 2 ∧ w = 2))
    (hwlt : w < e) :
    Set.Infinite {a : ℕ | 1 < a ∧ Nat.Coprime r a ∧ ¬ ∃ v, TetrationConstantSpeed r a v} := by
  let : Fact p.Prime := ⟨hp⟩
  let m := ordCompl[p] r
  have hm : 0 < m := Nat.ordCompl_pos p hr
  have hre : r = p ^ e * m := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self r p).symm
    have hm' : m = r / p ^ e := by
      dsimp [m]
      rw [Nat.factorization_def _ hp, he]
    rw [hm']
    simpa only [Nat.factorization_def _ hp, he] using h
  let f := fun k : ℕ => 1 + (p ^ w * m ^ 2) * (1 + k * p)
  have hcoef : 0 < p ^ w * m ^ 2 := Nat.mul_pos (pow_pos hp.pos _) (pow_pos hm _)
  apply Set.infinite_of_injective_forall_mem (f := f)
  · intro x y hxy
    change 1 + (p ^ w * m ^ 2) * (1 + x * p) =
      1 + (p ^ w * m ^ 2) * (1 + y * p) at hxy
    exact Nat.eq_of_mul_eq_mul_right hp.pos (Nat.add_left_cancel
      (Nat.eq_of_mul_eq_mul_left hcoef (Nat.add_left_cancel hxy)))
  · intro k
    let a := f k
    have ha : 1 < a := by
      change 1 < 1 + (p ^ w * m ^ 2) * (1 + k * p)
      exact Nat.lt_add_of_pos_right (Nat.mul_pos hcoef (by omega))
    have haeq : a - 1 = p ^ w * (m ^ 2 * (1 + k * p)) := by
      simp [a, f, Nat.mul_assoc]
    have hd : ¬ p ∣ 1 + k * p := by
      intro h
      exact hp.not_dvd_one (by simpa using Nat.dvd_sub h (dvd_mul_left p k))
    have hn : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hr
    have hv : padicValNat p (a - 1) = w := by
      have hrest : ¬p ∣ m ^ 2 * (1 + k * p) :=
        fun h => (hp.dvd_mul.mp h).elim (fun hx => hn (hp.dvd_of_dvd_pow hx)) hd
      have hrest0 : m ^ 2 * (1 + k * p) ≠ 0 :=
        (Nat.mul_pos (pow_pos hm _) (by omega)).ne'
      rw [haeq, padicValNat.mul (pow_ne_zero _ hp.ne_zero) hrest0,
        padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hrest, add_zero]
    have hother (q : ℕ) (hq : q.Prime) (hne : q ≠ p) :
        2 * padicValNat q r ≤ padicValNat q (a - 1) := by
      let : Fact q.Prime := ⟨hq⟩
      have hD : m ^ 2 ∣ a - 1 := by
        rw [haeq]
        exact (dvd_mul_right _ _).trans (dvd_mul_left _ _)
      rw [other_valuation242 hr hp hq hne hre]
      rw [← padicValNat.pow]
      apply (padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt ha)).mp
      exact (pow_padicValNat_dvd (p := q)).trans hD
    refine ⟨ha, certificate242 (u := w) (c := w) hr ha hp (by omega) he ?_ (by omega) (by omega) ?_
      (hv.symm ▸ hw) hother⟩
    · exact Nat.not_dvd_of_pos_of_lt hw hwlt
    · intro b
      rcases hmix with ⟨hp2, rfl⟩ | ⟨rfl, rfl⟩
      · have hdiv : p ∣ a - 1 := dvd_of_one_le_padicValNat (by omega)
        rw [gap_valuation_odd242 ha (hp.odd_of_ne_two hp2) hdiv, hv]
        omega
      · have hdiv : 2 ∣ a - 1 := dvd_of_one_le_padicValNat (by omega)
        have h4 : 4 ∣ a - 1 := by rw [haeq]; exact dvd_mul_right _ _
        have hp1 : padicValNat 2 (a + 1) = 1 := by
          obtain ⟨t, ht⟩ := h4
          have hEq : a + 1 = 2 * (2 * t + 1) := by omega
          have hnot : ¬2 ∣ 2 * t + 1 := by omega
          rw [hEq, padicValNat.mul (by decide) (by omega), padicValNat.eq_zero_of_not_dvd hnot,
            add_zero]
          exact padicValNat.self (by decide)
        rw [gap_valuation_two242 ha hdiv, hv, hp1]
