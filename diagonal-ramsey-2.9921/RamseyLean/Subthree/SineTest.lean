import Subthree.SineBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! The projection test and a global bound for its linearization. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}

def dot (a v : I → ℝ) := ∑ l, a l * v l

theorem sine_test (h : ProductBound μ ν L b) (hs : AC σ μ) (A : W → I → ℝ)
    (hd : ν.mean (fun y => lengthSq (D y)) ≤ 1) (θ : ℝ) :
    σ.mean (fun i => ν.mean (fun y => L i y * (1 + sin (θ * dot (A i) (D y))/2))) ≤
      b * (10 + 2*KL σ μ + 4*θ^2*σ.mean (fun i => lengthSq (A i))) := by
  rw [σ.mean_comm ν (fun i y => L i y * (1 + sin (θ * dot (A i) (D y))/2))]
  exact (class_budget h hs A D θ).trans (mul_le_mul_of_nonneg_left
    (average_budget σ A hd θ) h.pos.le)

lemma sin_error (x : ℝ) : |x - sin x| ≤ 2*x^2 := by
  rcases le_total |x| 1 with he|he
  · apply (Real.abs_sub_sin_le x).trans
    have ht := mul_le_mul_of_nonneg_left he (sq_nonneg |x|)
    rw [← pow_succ,mul_one,sq_abs] at ht
    change |x| ^ 3 ≤ x^2 at ht
    linarith only [ht,sq_nonneg x]
  apply (abs_sub _ _).trans
  have ha := mul_le_mul_of_nonneg_right he (abs_nonneg x)
  rw [← sq,sq_abs,one_mul] at ha
  linarith only [he,ha,Real.abs_sin_le_one x]

lemma linearize {x M : ℝ} (hx : |x| ≤ M) (θ F : ℝ) :
    θ/2 * (x*F) ≤ x * (1+sin (θ*F)/2) - x + M*θ^2*F^2 := by
  have he := (le_abs_self (x * (θ*F - sin (θ*F)))).trans
    ((abs_mul _ _).le.trans (mul_le_mul hx (sin_error _) (abs_nonneg _)
      ((abs_nonneg x).trans hx)))
  linarith only [he]

end Subthree.Signs
