import Subthree.GaussianSeries

/-! The columns indexed by multiplicities have Gaussian pairings in any finite dimension. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

def coherent (x : Vec I) (k : I → ℕ) := ∏ i, atom (x i ()) (k i)

def total (k : I → ℕ) := ∑ i, (k i:ℝ)

lemma coherent_pair (x y : Vec I) :
    HasSum (fun k => coherent x k*coherent y k) (exp (-(‖x-y‖^2)/2)) := by
  have he := product_series (fun i m => atom (x i ()) m * atom (y i ()) m)
    (fun i => exp (-((x i ()-y i ())^2)/2)) (fun i => atom_series _ _)
  simp only [prod_mul_distrib,← Real.exp_sum,← sum_div,sum_neg_distrib] at he
  rw [squares]
  exact he

lemma coherent_total (x : Vec I) : HasSum (fun k => coherent x k ^ 2) 1 := by
  simpa only [sq,sub_self,norm_zero,zero_mul,neg_zero,zero_div,exp_zero] using coherent_pair x x

lemma coherent_mean (x : Vec I) :
    HasSum (fun k => coherent x k^2*total k) (‖x‖^2) := by
  rw [squares]
  unfold coherent total
  simp only [← prod_pow]
  exact product_code (fun i m => atom (x i ()) m^2) (fun _ m => (m:ℝ))
    (fun i => (x i ())^2) (fun _ => atom_total _) fun _ => atom_mean _


end Coupling

end Subthree.Frob
