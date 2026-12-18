-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Arith.Congruence.ZhangLComplexityEventualStability

open D5.S3.Arith.Congruence.KumarPengTranModularComplexity (Expr)
open D5.S3.Arith.Congruence.ZhangLComplexityEventualStability (value complexity A claim result)

private def copyExpr : Expr → ZhangStabilityExpr
  | .x => .x
  | .add left right => .add (copyExpr left) (copyExpr right)
  | .mul left right => .mul (copyExpr left) (copyExpr right)

private theorem copyExpr_surjective : Function.Surjective copyExpr := by
  intro e
  induction e with
  | x => exact ⟨Expr.x, rfl⟩
  | add left right ihLeft ihRight =>
    obtain ⟨upLeft, hLeft⟩ := ihLeft
    obtain ⟨upRight, hRight⟩ := ihRight
    exact ⟨Expr.add upLeft upRight, by simp only [copyExpr, hLeft, hRight]⟩
  | mul left right ihLeft ihRight =>
    obtain ⟨upLeft, hLeft⟩ := ihLeft
    obtain ⟨upRight, hRight⟩ := ihRight
    exact ⟨Expr.mul upLeft upRight, by simp only [copyExpr, hLeft, hRight]⟩

private theorem copyExpr_leaves (e : Expr) :
    zhangStabilityLeaves (copyExpr e) = e.leaves := by
  induction e <;> simp_all only [copyExpr, zhangStabilityLeaves, Expr.leaves]

private theorem copyExpr_value (base : ℕ) (e : Expr) :
    zhangStabilityValue base (copyExpr e) = value base e := by
  induction e <;> simp_all only [copyExpr, zhangStabilityValue, value]

private theorem zhangStabilityComplexity_eq (base n : ℕ) :
    zhangStabilityComplexity base n = complexity base n := by
  unfold zhangStabilityComplexity complexity
  apply congrArg (sInf : Set ℕ → ℕ)
  apply Set.ext
  intro k
  change (∃ e : ZhangStabilityExpr,
    zhangStabilityLeaves e = k ∧ zhangStabilityValue base e = n) ↔
      (∃ e : Expr, e.leaves = k ∧ value base e = n)
  constructor
  · rintro ⟨e, hLeaves, hValue⟩
    obtain ⟨upstream, hCopy⟩ := copyExpr_surjective e
    exact ⟨upstream,
      by rw [← copyExpr_leaves upstream, hCopy, hLeaves],
      by rw [← copyExpr_value base upstream, hCopy, hValue]⟩
  · rintro ⟨e, hLeaves, hValue⟩
    exact ⟨copyExpr e, (copyExpr_leaves e).trans hLeaves, (copyExpr_value base e).trans hValue⟩

theorem wishpool_solution : wishpool_target_prop := by
  simpa only [wishpool_target_prop, zhangStabilitySet, claim, A, Set.mem_setOf_eq,
    zhangStabilityComplexity_eq] using result
