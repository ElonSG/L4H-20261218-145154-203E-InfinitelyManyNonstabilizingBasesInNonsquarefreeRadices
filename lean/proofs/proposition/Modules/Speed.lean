import Valuation

theorem gap_radix_iff242 {r a b n : ℕ} (hr : r ≠ 0) (ha : 1 < a) :
    Nat.ModEq (r ^ n) (Tower242 a b) (Tower242 a (b + 1)) ↔
      ∀ p : ℕ, p.Prime → n * padicValNat p r ≤ padicValNat p (gap242 a b) := by
  rw [Nat.modEq_iff_dvd' (tower_strict242 ha b).le, ← gap242,
    ← Nat.factorization_le_iff_dvd (pow_ne_zero _ hr) (gap_pos242 ha b).ne',
    Nat.factorization_pow, Finsupp.le_def]
  constructor
  · intro h p hp
    simpa only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, Nat.factorization_def _ hp] using h p
  · intro h p
    by_cases hp : p.Prime
    · simpa only [Finsupp.smul_apply, nsmul_eq_mul, Nat.cast_id, Nat.factorization_def _ hp] using h p hp
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

theorem stable_digits242 {r a p e c u : ℕ} (hr : r ≠ 0) (ha : 1 < a)
    (hp : p.Prime) (he : 0 < e) (her : padicValNat p r = e)
    (hval : ∀ b, padicValNat p (gap242 a b) = u + b * c)
    (hother : ∀ b q, q.Prime → q ≠ p →
      (u + b * c) / e * padicValNat q r ≤ padicValNat q (gap242 a b))
    (b n : ℕ) :
    Nat.ModEq (r ^ n) (Tower242 a b) (Tower242 a (b + 1)) ↔ n ≤ (u + b * c) / e := by
  rw [gap_radix_iff242 hr ha]
  constructor
  · intro h
    exact (Nat.le_div_iff_mul_le he).mpr (by simpa only [her, hval] using h p hp)
  · intro h q hq
    rcases eq_or_ne q p with rfl | hne
    · rw [her, hval]
      exact (Nat.le_div_iff_mul_le he).mp h
    · exact (Nat.mul_le_mul_right _ h).trans (hother b q hq hne)

theorem nonconstant_of_digits242 {r a e c u : ℕ} (he : 0 < e) (hnd : ¬ e ∣ c)
    (hdigits : ∀ b n, Nat.ModEq (r ^ n) (Tower242 a b) (Tower242 a (b + 1)) ↔
      n ≤ (u + b * c) / e) :
    ¬ ∃ v, TetrationConstantSpeed r a v := by
  rintro ⟨v, B, hB, hconst⟩
  let s := fun b : ℕ => (u + b * c) / e
  have hstep (b : ℕ) (hb : B ≤ b + 1) : s (b + 1) = s b + v := by
    obtain ⟨_, n, h1, h2, h3, h4⟩ := hconst (b + 1) hb
    rw [Nat.add_sub_cancel] at h1 h2
    have h1' := (hdigits b n).mp h1
    have h2' := mt (hdigits b (n + 1)).mpr h2
    have h3' := (hdigits (b + 1) (n + v)).mp h3
    have h4' := mt (hdigits (b + 1) (n + v + 1)).mpr h4
    dsimp [s]
    omega
  have hperiod (k : ℕ) : s (B + k) = s B + k * v := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.add_succ, hstep (B + k) (by omega), ih, Nat.succ_mul, Nat.add_assoc]
  have hshift : s (B + e) = s B + c := by
    dsimp [s]
    rw [Nat.add_mul, ← Nat.add_assoc, Nat.add_mul_div_left _ _ he]
  have hc : e * v = c := Nat.add_left_cancel ((hperiod e).symm.trans hshift)
  exact hnd ⟨v, hc.symm⟩
