import Subthree.SignRepeat
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! The repetition limit is the sine of the pairing. No uniformity
in dimension is required since the test is applied on finite spaces. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}

omit [DecidableEq I] in
lemma euler_copies (m : ℕ) (a v : I → ℝ) :
    euler (copies m a) (copies m v) =
      ∏ i, (1 + (((a i*v i : ℝ) : ℂ)*Complex.I) / m)^m := by
  unfold euler
  rw [Fintype.prod_prod_type]
  simp only [copies,div_mul_div_comm,← sq,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp only [Complex.ofReal_div,Complex.ofReal_natCast,div_mul_eq_mul_div,
    prod_const,card_univ,Fintype.card_fin]

omit [DecidableEq I] in
lemma euler_limit (a v : I → ℝ) :
    Tendsto (fun m => euler (copies m a) (copies m v)) atTop
      (𝓝 (Complex.exp (((∑ i, a i*v i : ℝ) : ℂ)*Complex.I))) := by
  simp only [euler_copies,Complex.ofReal_sum,sum_mul,Complex.exp_sum]
  exact tendsto_finsetProd _ (fun i _ => Complex.tendsto_one_add_div_pow_exp _)

lemma pair_limit (a v : I → ℝ) :
    Tendsto (fun m => (law fair (I × Fin m)).mean
      (fun z => tilt (copies m a) z * wave (copies m v) z))
        atTop (𝓝 (1 + sin (∑ i, a i*v i) / 2)) := by
  have ht := Complex.continuous_im.continuousAt.tendsto.comp (euler_limit a v)
  rw [Complex.exp_ofReal_mul_I_im] at ht
  simp only [pair]
  exact (ht.div_const 2).const_add 1

end Subthree.Signs
