import Subthree.BlockSquares

/-! Charge a removed inner product to a weighted squared kernel on its own two endpoints. -/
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

def endpoint (x : W → Vec I) (i k : W) := ‖x i‖^2 * kernel x i k ^ 2

def toll (x : W → Vec I) (i k : W) :=
  kernel x i k ^ 2 + endpoint x i k + endpoint x k i

omit [Fintype W] in
lemma toll_eq (x : W → Vec I) (i k : W) :
    toll x i k = (1+‖x i‖^2+‖x k‖^2)*kernel x i k ^ 2 := by
  unfold toll endpoint kernel
  rw [real_inner_comm (x i) (x k)]
  ring

lemma endpoint_bound (hv : Variance μ x b) :
    μ.avg (endpoint x) ≤ b * μ.mean (fun i => ‖x i‖^4) := by
  rw [Weights.avg_rows,← Weights.mean_scale]
  apply μ.mean_mono
  intro i
  have hs (k : W) : kernel x i k = ⟪x k,x i⟫ := real_inner_comm _ _
  change μ.mean (fun k => endpoint x i k) ≤ b * ‖x i‖^4
  simp only [endpoint,hs,Weights.mean_scale]
  exact (mul_le_mul_of_nonneg_left (hv (x i)) (sq_nonneg _)).trans_eq (by ring)

lemma toll_bound (hv : Variance μ x b) (hb : 0 ≤ b)
    (h : μ.mean (fun i => ‖x i‖^4) ≤ C^2) :
    μ.avg (toll x) ≤ b*(1+3*C^2) := by
  have hg : μ.mean (fun i => ‖x i‖^2) ≤ 1+C^2 := by
    refine le_trans ?_ (add_le_add (μ.mean_const 1).le h)
    rw [← Weights.mean_add]
    exact μ.mean_mono fun i => by nlinarith [sq_nonneg (‖x i‖^2-1)]
  have hh : μ.avg (fun i k => endpoint x k i) = μ.avg (endpoint x) := by
    rw [Weights.avg_columns,Weights.avg_rows μ (endpoint x)]
  unfold toll
  rw [Weights.avg_add,Weights.avg_add,hh]
  have he := (endpoint_bound hv).trans (mul_le_mul_of_nonneg_left h hb)
  have hu := (gram_variance hv).trans (mul_le_mul_of_nonneg_left hg hb)
  unfold gramMoment at hu
  linarith only [he,hu]


end Localize

end Residual

end Subthree.Frob
