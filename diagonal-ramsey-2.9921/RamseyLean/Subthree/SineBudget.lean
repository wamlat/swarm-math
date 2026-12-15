import Subthree.ClassScale

/-! Move every class back to the original coordinates before
summing, then use just the average squared column length. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}

lemma class_budget (h : ProductBound μ ν L b) (hs : AC σ μ) (A : W → I → ℝ)
    (D : V → I → ℝ) (θ : ℝ) :
    ν.mean (fun y => σ.mean (fun i => L i y * (1 + sin (θ * ∑ j, A i j * D y j)/2))) ≤
      b * (2 + ν.mean (fun y => 6 + 2*KL σ μ +
        2*θ^2*σ.mean (fun i => lengthSq (A i))*((band (D y):ℝ)+1) + 2*band (D y))) := by
  apply sum_classes h.pos.le (fun y => band (D y))
  intro k
  have he := sine_class h hs (fun y => band (D y) = k) (Nat.cast_nonneg k)
    (fun i => testRow θ k (A i)) (fun y => unit_le (D y))
  simp only [test_cost] at he
  refine le_trans (le_of_eq ?_) (he.trans_eq ?_)
  · apply congrArg ν.mean
    funext y
    by_cases hy : band (D y) = k
    · subst k
      simp only [pair_scale]
    simp only [hy,ite_false]
  congr 2
  apply congrArg ν.mean
  funext y
  by_cases hy : band (D y) = k
  · simp [hy]
  simp [hy]

lemma average_budget (σ : Weights W) (A : W → I → ℝ)
    (hd : ν.mean (fun y => lengthSq (D y)) ≤ 1) (θ : ℝ) :
    2 + ν.mean (fun y => 6 + 2*KL σ μ +
      2*θ^2*σ.mean (fun i => lengthSq (A i))*((band (D y):ℝ)+1) + 2*band (D y)) ≤
        10 + 2*KL σ μ + 4*θ^2*σ.mean (fun i => lengthSq (A i)) := by
  have hn := (ν.mean_mono (fun y => band_le (D y))).trans hd
  have ha := σ.mean_nonneg (fun i => length_nn (A i))
  simp only [Weights.mean_add,Weights.mean_scale,Weights.mean_const]
  linarith only [hn,mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg θ) ha)]

end Subthree.Signs
