import Subthree.SignWave

/-! Computing the joint mean exactly gives an Euler product. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}

def euler (a v : I → ℝ) : ℂ := ∏ i, (1 + ((a i*v i : ℝ) : ℂ) * Complex.I)

lemma phase_mean (a v : I → ℝ) :
    ∑ z, (((law fair I).mass z * tilt a z : ℝ) : ℂ) * phase v z = euler a v := by
  unfold euler
  simp_rw [← spin_mean]
  rw [Fintype.prod_sum (κ := fun _ : I => Bool)
    (fun i u => ((fair.mass u * bias (a i) u : ℝ) : ℂ) * spin (v i) u)]
  simp only [law,tilt,joint,phase,prod_mul_distrib,Complex.ofReal_mul,Complex.ofReal_prod]

lemma phase_imaginary (a v : I → ℝ) :
    (law fair I).mean (fun z => tilt a z * (phase v z).im) = (euler a v).im := by
  rw [← phase_mean,Complex.im_sum]
  simp only [Weights.mean,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,mul_assoc]

lemma pair (a v : I → ℝ) :
    (law fair I).mean (fun z => tilt a z * wave v z) = 1 + (euler a v).im / 2 := by
  simp only [wave,mul_add,mul_one,div_eq_mul_inv,← mul_assoc,Weights.mean_add,
    tilt_mean,Weights.mean_right,phase_imaginary]

end Subthree.Signs
