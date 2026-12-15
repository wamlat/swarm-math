import Subthree.GraphPolar

/-! Conditional expectation preserves bounded length and does not increase directional variance. -/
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

lemma guess_inner (μ : Weights W) (t : W → W) (x : W → Vec I) (v : Vec I) (i : W) :
    ⟪guess μ t x i,v⟫ = (law μ t i).mean (fun k => ⟪x k,v⟫) := by
  rw [real_inner_comm,guess,test_average]
  exact congrArg (law μ t i).mean (funext fun _ => real_inner_comm _ _)

lemma variance_guess (hx : Variance μ x b) (t : W → W) :
    Variance μ (guess μ t x) b := by
  intro v
  apply le_trans _ (hx v)
  conv_rhs => rw [← preserve μ t (fun i => ⟪x i,v⟫^2)]
  apply μ.mean_mono
  intro i
  rw [guess_inner]
  exact Mixed.sq_mean _ _

lemma guess_map (μ : Weights W) (t : W → W) (x : W → Vec I) (A : Matrix J I ℝ) :
    guess μ t (projectRows A x) = projectRows A (guess μ t x) := by
  funext i
  simp only [guess,average,projectRows,Matrix.mul_sum,Matrix.mul_smul]

lemma noise_inner (μ : Weights W) (t : W → W) (x : W → Vec I) (v : Vec I) (i : W) :
    ⟪noise μ t x i,v⟫ = ⟪x i,v⟫ - (law μ t i).mean (fun k => ⟪x k,v⟫) := by
  rw [noise,inner_sub_left,guess_inner]

end Localize

end Residual

end Subthree.Frob
