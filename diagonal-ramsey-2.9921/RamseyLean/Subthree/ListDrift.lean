import Subthree.ListEnergy

/-! The exponential Gram moment also bounds the drift of an independent sum. -/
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

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

def momentLog (μ : Weights W) (x : W → Vec I) (c : ℝ) :=
  log (μ.avg fun i j => exp (c*kernel x i j))

lemma drift (μ : Weights W) (x : W → Vec I) (c : ℝ) :
    c*‖meanVec μ x‖^2 ≤ momentLog μ x c := by
  have he : exp (c*‖meanVec μ x‖^2) ≤ μ.avg fun i j => exp (c*kernel x i j) := by
    rw [mean_square,Weights.avg_rows,Weights.avg_rows,← Weights.mean_scale]
    apply (exp_mean μ _).trans
    apply μ.mean_mono
    intro i
    rw [← Weights.mean_scale]
    exact exp_mean μ _
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

structure Source (μ : Weights W) (x : W → Vec I) (N c C : ℝ) : Prop where
  rate : 0 < c
  length : energy μ x ≤ C*N
  moment : momentLog μ x c ≤ C
  cost : 0 ≤ C

variable {N : ℝ}

lemma Source.sum (hx : Source μ x N c C) (hn : (n:ℝ) ≤ N) :
    energy (draws n μ) (sumVec x) ≤ (C+C/c)*(n*N) := by
  have hc := hx.rate
  have hm := (le_div_iff₀' hc).mpr ((drift μ x c).trans hx.moment)
  rw [list_energy]
  have h₁ := mul_le_mul_of_nonneg_left hx.length (Nat.cast_nonneg n)
  have h₂ := mul_le_mul (mul_le_mul_of_nonneg_left
    ((sub_le_self (n:ℝ) zero_le_one).trans hn) (Nat.cast_nonneg _))
    hm (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg n) ((Nat.cast_nonneg n).trans hn))
  exact (add_le_add h₁ h₂).trans_eq (by ring)


end Coupling

end Subthree.Frob
