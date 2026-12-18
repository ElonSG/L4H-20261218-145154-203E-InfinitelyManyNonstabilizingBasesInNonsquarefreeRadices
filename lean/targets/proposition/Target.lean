import Mathlib

/-- The radix-r congruence speed at positive height b equals v. -/
def TetrationSpeedAt (r a b v : ℕ) : Prop :=
  1 ≤ b ∧ ∃ n : ℕ,
    Nat.ModEq (r ^ n) (hyperoperation 4 a (b - 1)) (hyperoperation 4 a b) ∧
    ¬ Nat.ModEq (r ^ (n + 1)) (hyperoperation 4 a (b - 1)) (hyperoperation 4 a b) ∧
    Nat.ModEq (r ^ (n + v)) (hyperoperation 4 a b) (hyperoperation 4 a (b + 1)) ∧
    ¬ Nat.ModEq (r ^ (n + v + 1)) (hyperoperation 4 a b) (hyperoperation 4 a (b + 1))

/-- The source's eventual fixed value, without choosing an undefined minimum height. -/
def TetrationConstantSpeed (r a v : ℕ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B ≤ b → TetrationSpeedAt r a b v

/-- Conjecture 3.1, coprime-infinitude assertion for non-squarefree radices. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 1 < r → ¬ Squarefree r →
    Set.Infinite {a : ℕ | 1 < a ∧ Nat.Coprime r a ∧
      ¬ ∃ v : ℕ, TetrationConstantSpeed r a v}
