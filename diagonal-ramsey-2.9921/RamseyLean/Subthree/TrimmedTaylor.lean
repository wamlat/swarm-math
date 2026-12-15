import Subthree.TrimError

/-! Average Taylor bound for the normalized exponential test with an arbitrary signed remainder. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b s : ℝ}
  {h : W → ℝ} {k : V → ℝ}

variable {w : W → V → ℝ} {a c d : ℝ}

def normalized (μ : Weights W) (ν : Weights V) (ε : ℝ) (Z : W → V → ℝ) :=
  trimmed μ ν fun i j => exp (ε * Z i j)

lemma norm_cap (μ : Weights W) (ν : Weights V) (ε : ℝ) (Z : W → V → ℝ) :
    MarginalCap μ ν (normalized μ ν ε Z) :=
  trimmed_cap μ ν (fun _ _ => (exp_pos _).le)

lemma normalized_error {ε : ℝ} (hc : 0 < c) (he : 0 ≤ ε) (hb : 2*ε ≤ c)
    (μ : Weights W) (ν : Weights V) {X P Q Z : W → V → ℝ}
    (hp : ∀ i j, 0 ≤ P i j) (hq : ∀ i j, 0 ≤ Q i j)
    (hz : ∀ i j, Z i j = X i j + P i j - Q i j) :
    μ.mean (fun i => ν.mean fun j => |normalized μ ν ε Z i j - 1 - ε*X i j|) ≤
      ε*(μ.mean (fun i => ν.mean (P i)) + μ.mean (fun i => ν.mean (Q i))) +
      (ε/c)^2*(9*μ.mean (fun i => ν.mean fun j => exp (c*Z i j)) +
        μ.mean (fun i => ν.mean fun j => exp (c*|X i j|))) := by
  apply (trim_error μ ν (w := fun i j => exp (ε*Z i j))
    (fun _ _ => (exp_pos _).le) (fun i j => ε*X i j)).trans
  apply (μ.mean_mono fun i => ν.mean_mono fun j =>
    taylor_charge hc he hb (hp i j) (hq i j) (hz i j)).trans_eq
  simp only [Weights.mean_add,Weights.mean_scale]

end Normal
end Subthree.Ent
