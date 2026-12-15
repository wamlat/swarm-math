import Subthree.CoupledChange

/-! Recenter the Gaussian kernel independently at each column and expand by tensor degree. -/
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

variable {x : W → Vec I} {y : W → Vec J} {z : W → Vec K}

def weight (ℓ : ℝ) (m : ℕ) := (m.factorial:ℝ)*ℓ^m

lemma weight_pos (hl : 0 < ℓ) (m : ℕ) : 0 < weight ℓ m := by
  unfold weight
  positivity

def radial (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (j i : W) :=
  √(μ.mass i)*exp (-(‖x i-x j‖^2)/(2*ℓ))

def layer (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (j : W) (m : ℕ) (i : W) :=
  radial μ x ℓ j i • tensorPower m (x i-x j)

lemma radial_eq (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (i j : W) :
    gauss μ x ℓ i j = √(μ.mass j)*radial μ x ℓ j i := by
  simp only [gauss,radial,Matrix.of_apply]
  ring

lemma center_eq (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (j i k : W) :
    radial μ x ℓ j i * radial μ x ℓ j k * exp (⟪x i-x j,x k-x j⟫/ℓ) = gauss μ x ℓ i k := by
  unfold radial gauss
  rw [Matrix.of_apply,mul_mul_mul_comm,mul_assoc,← exp_add,← exp_add]
  congr 2
  rw [← sub_sub_sub_cancel_right (x i) (x k) (x j),norm_sub_sq_real (x i-x j) (x k-x j)]
  ring

lemma layer_pair (μ : Weights W) (x : W → Vec I) (ℓ : ℝ) (j i k : W) :
    HasSum (fun m => ⟪layer μ x ℓ j m i,layer μ x ℓ j m k⟫ / weight ℓ m)
      (gauss μ x ℓ i k) := by
  let t := ⟪x i-x j,x k-x j⟫/ℓ
  have hh : HasSum (fun m : ℕ => t^m/m.factorial) (exp t) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp t
  rw [← center_eq μ x ℓ j]
  convert hh.mul_left (radial μ x ℓ j i*radial μ x ℓ j k) using 1
  funext m
  simp only [layer,real_inner_smul_left,real_inner_smul_right,power_scalar,t,div_pow,weight]
  ring


end Coupling

end Subthree.Frob
