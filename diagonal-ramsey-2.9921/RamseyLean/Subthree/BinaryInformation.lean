import Subthree.EntropyCode

/-! Revealing a single event costs at most its probability times an arbitrary real price plus the exponential correction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

open Coins

lemma binary (μ : Weights W) (z : W → W) (b : W → Bool) (a : ℝ) :
    info μ (Observe.join z b) ≤ info μ z + a * μ.mean (fun i => bit (b i)) + exp (-a) := by
  let q (j : W × Bool) := (pushed μ z).mass j.1 * exp (-(a * bit j.2))
  have hq (j : W × Bool) : 0 ≤ q j := mul_nonneg ((pushed μ z).nonneg _) (exp_pos _).le
  let p := output μ (fun i => (z i,b i))
  have hp (j : W × Bool) (hj : 0 < p.mass j) : 0 < q j := by
    obtain ⟨i,hi,rfl⟩ := realizes _ _ _ hj
    dsimp only [q]
    rw [pushed_weight]
    exact mul_pos (weight_positive hi z) (exp_pos _)
  have ht : ∑ j, q j = exp (-a) + 1 := by
    rw [Fintype.sum_prod_type]
    simp only [q,Fintype.sum_bool,bit,ite_true,Bool.false_eq_true,ite_false,mul_one,
      mul_zero,neg_zero,exp_zero,sum_add_distrib,← sum_mul,Weights.total,one_mul]
  rw [join_entropy]
  apply (entropy_code p q hq hp).trans
  rw [ht,add_sub_cancel_right,info,← Weights.mean_scale,← Weights.mean_add]
  apply le_of_eq
  congr 1
  rw [show p = output μ (fun i => (z i,b i)) from rfl,output_mean]
  refine Ent.eq_mean _ fun i hi => ?_
  dsimp only [q]
  rw [pushed_weight,Real.log_mul (weight_positive hi z).ne' (exp_pos _).ne',Real.log_exp]
  ring


end Partition

end Quad
end Subthree.Frob
