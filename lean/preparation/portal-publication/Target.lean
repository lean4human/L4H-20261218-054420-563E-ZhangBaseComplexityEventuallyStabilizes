import Mathlib

inductive ZhangStabilityExpr where
  | x : ZhangStabilityExpr
  | add : ZhangStabilityExpr → ZhangStabilityExpr → ZhangStabilityExpr
  | mul : ZhangStabilityExpr → ZhangStabilityExpr → ZhangStabilityExpr

def zhangStabilityLeaves : ZhangStabilityExpr → ℕ
  | .x => 1
  | .add left right => zhangStabilityLeaves left + zhangStabilityLeaves right
  | .mul left right => zhangStabilityLeaves left + zhangStabilityLeaves right

def zhangStabilityValue (base : ℕ) : ZhangStabilityExpr → ℕ
  | .x => base
  | .add left right => zhangStabilityValue base left + zhangStabilityValue base right
  | .mul left right => zhangStabilityValue base left * zhangStabilityValue base right

noncomputable def zhangStabilityComplexity (base n : ℕ) : ℕ :=
  sInf {k | ∃ e : ZhangStabilityExpr,
    zhangStabilityLeaves e = k ∧ zhangStabilityValue base e = n}

def zhangStabilitySet (base : ℕ) : Set ℕ :=
  {n | 0 < n ∧ base ∣ n ∧ ∀ m : ℕ,
    zhangStabilityComplexity base (base ^ m * n) = m + zhangStabilityComplexity base n}

def wishpool_target_prop : Prop :=
  ∀ (base : ℕ), 1 < base → ∀ (n : ℕ), 0 < n → base ∣ n →
    ∃ m₀ : ℕ, base ^ m₀ * n ∈ zhangStabilitySet base
