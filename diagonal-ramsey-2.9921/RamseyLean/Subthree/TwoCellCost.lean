import Subthree.NoiseGram

/-! The mass cost of conditioning two independent rows on a common cell. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

lemma cell_pair (t : W → W) {i : W} (hi : 0 < μ.mass i)
    (hR : ∀ j k, 0 ≤ R j k) :
    weight μ t i ^ 2 * (law μ t i).avg R ≤ μ.avg R := by
  rw [Weights.avg_rows,Weights.avg_rows,sq,mul_assoc,← Weights.mean_scale]
  have hw := weight_positive hi t
  refine le_trans ?_ (cost_inside (f := fun j => μ.mean (R j)) t hi
    (fun j => μ.mean_nonneg (hR j)))
  exact mul_le_mul_of_nonneg_left ((law μ t i).mean_mono fun j => cost_inside t hi (hR j)) hw.le

omit [DecidableEq W] in
lemma average_square (μ : Weights W) (x : W → Vec I) :
    ‖average μ x‖^2 = μ.avg (kernel x) := by
  rw [← real_inner_self_eq_norm_sq,test_average,Weights.avg_rows]
  apply congrArg μ.mean
  funext i
  rw [real_inner_comm,test_average]
  rfl

omit [DecidableEq W] in
lemma average_exp (μ : Weights W) (x : W → Vec I) (ha : 0 < a) :
    exp (a*‖average μ x‖^2) ≤ μ.avg (fun i j => exp (a*|kernel x i j|)) := by
  rw [average_square,← Weights.avg_scale,Weights.avg_rows,Weights.avg_rows]
  apply (exp_mean _ _).trans
  apply μ.mean_mono
  intro i
  exact (exp_mean _ _).trans (μ.mean_mono fun j =>
    exp_monotone (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le))

end Localize

end Residual

end Subthree.Frob
