import Subthree.TwoCellCost

/-! The global exponential moment of the Gram kernel controls the average squared prediction. -/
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

lemma cell_energy (hx : Prior μ x n d b a C) (hc : 0 < C)
    (t : W → W) {i : W} (hi : 0 < μ.mass i) :
    a*‖guess μ t x i‖^2 ≤ log C + 2*(-log (weight μ t i)) := by
  have hw := weight_positive hi t
  have he := (cell_pair t hi (R := fun i j => exp (a*|kernel x i j|))
    fun _ _ => (exp_pos _).le).trans hx.overlap
  rw [show log C + 2*(-log (weight μ t i)) = log (C/weight μ t i ^2) by
    rw [Real.log_div hc.ne' (by positivity),Real.log_pow]; push_cast; ring]
  rw [Real.le_log_iff_exp_le (by positivity)]
  exact (average_exp _ _ hx.rate).trans ((le_div_iff₀' (sq_pos_of_pos hw)).mpr he)

lemma forecast_trace (hx : Prior μ x n d b a C) (hc : 0 < C) (t : W → W) :
    μ.mean (fun i => ‖guess μ t x i‖^2) ≤ (log C + 2*info μ t)/a := by
  have he := μ.mean_except (fun i hi => cell_energy hx hc t hi)
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_const,Weights.mean_scale] at he
  exact (le_div_iff₀' hx.rate).mpr he

lemma forecast_image (hx : Prior μ x n d b a C) (hc : 0 < C) (t : W → W)
    {A : Matrix I I ℝ} (ho : Op A H) :
    μ.mean (fun i => ‖guess μ t (projectRows A x) i‖^2) ≤ H^2*((log C + 2*info μ t)/a) := by
  rw [guess_map]
  apply le_trans _ (mul_le_mul_of_nonneg_left (forecast_trace hx hc t) (sq_nonneg _))
  rw [← Weights.mean_scale]
  exact μ.mean_mono fun i =>
    (pow_le_pow_left₀ (norm_nonneg _) (ho (guess μ t x i)) 2).trans_eq (mul_pow _ _ _)

end Localize

end Residual

end Subthree.Frob
