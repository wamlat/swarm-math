import Subthree.FeatureMarginal

/-! One replacement of a pivot works simultaneously for every bounded product multiplier. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

open Residual.Pivot Ent.Normal
variable {π₀ : Weights W} {γ₀ : Bool → Weights V}
  {P : W → W → ℝ} {H : Bool → W → V → ℝ}
  {Q : W → V → ℝ} {ξ a b : ℝ}

variable {L : W → V → ℝ} {T : W → W → ℝ}

def probe (μ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (T : W → W → ℝ) (Q : W → V → ℝ) (f : W → ℝ) (g : V → ℝ) :=
  paired μ ν L (fun v i => f i * T v i) (fun v y => g y * Q v y)

theorem probe_change (hx : Tracks z μ T a) (hy : Tracks z γ Q 1)
    (hr : Ent.RegularLaw ρ z n) (hc : Close τ ρ n) (ha : 0 < a)
    (hp : Pietsch.Control μ ν γ L B) (hs : ‖encode μ γ (Pietsch.kernel ν γ L)‖ ≤ B*(n:ℝ)^3)
    {f : W → ℝ} {g : V → ℝ} (hf : ∀ i, |f i| ≤ 1) (hg : ∀ y, |g y| ≤ 1) :
    |τ.mean (probe μ ν L T Q f g) - ρ.mean (probe μ ν L T Q f g)| ≤ B*eps n ^ 20 / a :=
  (hx.multiply hf).paired (hy.multiply hg) hr hc ha hp hs

lemma probe_eq (μ : Weights W) (ν : Weights V) (L : W → V → ℝ)
    (T : W → W → ℝ) (Q : W → V → ℝ) (f : W → ℝ) (g : V → ℝ) (v : W) :
    probe μ ν L T Q f g v =
      μ.mean (fun i => ν.mean (fun y => f i * g y * L i y * (T v i * Q v y))) := by
  unfold probe paired Ent.action
  simp_rw [← Weights.mean_scale]
  congr 1
  funext i
  congr 1
  funext y
  ring


end Features

end Subthree
