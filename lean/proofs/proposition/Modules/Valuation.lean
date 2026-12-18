import Target

abbrev Tower242 (a b : ℕ) := hyperoperation 4 a b

def gap242 (a b : ℕ) := Tower242 a (b + 1) - Tower242 a b

theorem tower_step242 (a b : ℕ) : Tower242 a (b + 1) = a ^ Tower242 a b := by
  exact (hyperoperation_recursion 3 a b).trans (hyperoperation_three a _)

theorem tower_strict242 {a : ℕ} (ha : 1 < a) (b : ℕ) :
    Tower242 a b < Tower242 a (b + 1) := by
  induction b with
  | zero =>
    rw [show Tower242 a 0 = 1 from hyperoperation_ge_three_eq_one 1 a,
      show Tower242 a 1 = a from hyperoperation_ge_two_eq_self 2 a]
    exact ha
  | succ b ih =>
    calc
      Tower242 a (b + 1) = a ^ Tower242 a b := tower_step242 a b
      _ < a ^ Tower242 a (b + 1) := Nat.pow_lt_pow_right ha ih
      _ = Tower242 a (b + 1 + 1) := (tower_step242 a (b + 1)).symm

theorem gap_pos242 {a : ℕ} (ha : 1 < a) (b : ℕ) : 0 < gap242 a b :=
  Nat.sub_pos_of_lt (tower_strict242 ha b)

theorem gap_zero242 (a : ℕ) : gap242 a 0 = a - 1 := by
  unfold gap242
  rw [show Tower242 a 0 = 1 from hyperoperation_ge_three_eq_one 1 a,
    show Tower242 a 1 = a from hyperoperation_ge_two_eq_self 2 a]

theorem gap_step242 {a : ℕ} (ha : 1 < a) (b : ℕ) :
    gap242 a (b + 1) = a ^ Tower242 a b * (a ^ gap242 a b - 1) := by
  have hsum : Tower242 a (b + 1) = Tower242 a b + gap242 a b :=
    (Nat.add_sub_of_le (tower_strict242 ha b).le).symm
  have hexp : a ^ Tower242 a (b + 1) =
      a ^ Tower242 a b * a ^ gap242 a b := by
    rw [← pow_add, ← hsum]
  calc
    gap242 a (b + 1) = a ^ Tower242 a (b + 1) - a ^ Tower242 a b :=
      congrArg₂ (· - ·) (tower_step242 a (b + 1)) (tower_step242 a b)
    _ = _ := by rw [hexp, Nat.mul_sub, mul_one]

theorem gap_val_step242 {a p : ℕ} [Fact p.Prime] (ha : 1 < a)
    (hpa : ¬ p ∣ a) (b : ℕ) :
    padicValNat p (gap242 a (b + 1)) = padicValNat p (a ^ gap242 a b - 1) := by
  rw [gap_step242 ha]
  have hpos : 1 < a ^ gap242 a b := one_lt_pow₀ ha (gap_pos242 ha b).ne'
  rw [padicValNat.mul (pow_ne_zero _ (by omega)) (Nat.sub_ne_zero_of_lt hpos),
    padicValNat.pow, padicValNat.eq_zero_of_not_dvd hpa, mul_zero, zero_add]

theorem gap_valuation_odd242 {a p : ℕ} [Fact p.Prime] (ha : 1 < a)
    (hpodd : Odd p) (hbase : p ∣ a - 1) (b : ℕ) :
    padicValNat p (gap242 a b) = (b + 1) * padicValNat p (a - 1) := by
  have hpa : ¬ p ∣ a := by
    intro hd
    exact (Fact.out : Nat.Prime p).not_dvd_one
      (by simpa [Nat.sub_sub_self (by omega : 1 ≤ a)] using Nat.dvd_sub hd hbase)
  induction b with
  | zero => simp [gap_zero242]
  | succ b ih =>
    rw [gap_val_step242 ha hpa]
    have h := padicValNat.pow_sub_pow hpodd ha hbase hpa (gap_pos242 ha b).ne'
    rw [one_pow] at h
    rw [h, ih]
    ring

theorem gap_valuation_two242 {a : ℕ} (ha : 1 < a) (hbase : 2 ∣ a - 1)
    (b : ℕ) :
    padicValNat 2 (gap242 a b) =
      padicValNat 2 (a - 1) + b * (padicValNat 2 (a + 1) + padicValNat 2 (a - 1) - 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hpa : ¬ 2 ∣ a := by
    intro hd
    exact Nat.prime_two.not_dvd_one
      (by simpa [Nat.sub_sub_self (by omega : 1 ≤ a)] using Nat.dvd_sub hd hbase)
  have hinit : 1 ≤ padicValNat 2 (a - 1) :=
    one_le_padicValNat_of_dvd (Nat.sub_ne_zero_of_lt ha) hbase
  induction b with
  | zero => simp [gap_zero242]
  | succ b ih =>
    have hb : Even (gap242 a b) :=
      even_iff_two_dvd.mpr (dvd_of_one_le_padicValNat (by rw [ih]; omega))
    rw [gap_val_step242 ha hpa]
    have h := padicValNat.pow_two_sub_one ha hpa (gap_pos242 ha b).ne' hb
    rw [ih] at h
    rw [Nat.succ_mul]
    omega
