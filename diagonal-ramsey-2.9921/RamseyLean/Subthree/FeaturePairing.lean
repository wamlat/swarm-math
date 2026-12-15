import Subthree.FeatureExpect

/-! Interpret a mixed test as the weighted action of the same column kernel on a pair of observed coordinates. -/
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

lemma scalar_inner (ν : Weights V) (f g : V → ℝ) :
    ⟪Pivot.scalar ν f,Pivot.scalar ν g⟫ = ν.mean (fun y => f y * g y) := by
  rw [entries,Weights.mean]
  exact sum_congr rfl fun y _ => by
    simp only [Pivot.scalar,Tensor.vec,Matrix.of_apply]
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (ν.nonneg y)]

def paired (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (T : W → W → ℝ)
    (Q : W → V → ℝ) (v : W) :=
  μ.mean (fun i => T v i * Ent.action ν L (Q v) i)

lemma paired_eq (h : Pietsch.Control μ ν γ L B) (T : W → W → ℝ) (Q : W → V → ℝ)
    (a : ℝ) (v : W) :
    ⟪a • view μ T v,encode μ γ (Pietsch.kernel ν γ L)*((1:ℝ) • view γ Q v)⟫ =
      a * paired μ ν L T Q v := by
  rw [one_smul,view,view,real_inner_smul_left,scalar_action,h.action,scalar_inner]
  rfl

theorem Tracks.paired (hx : Tracks z μ T a) (hy : Tracks z γ Q 1)
    (hr : Ent.RegularLaw ρ z n) (hc : Close τ ρ n) (ha : 0 < a)
    (hp : Pietsch.Control μ ν γ L B) (hf : ‖encode μ γ (Pietsch.kernel ν γ L)‖ ≤ B*(n:ℝ)^3) :
    |τ.mean (paired μ ν L T Q) - ρ.mean (paired μ ν L T Q)| ≤ B*eps n ^ 20 / a := by
  have h := Block.bilinear hx hy hr hc hp.pos hp.op hf
  simp only [paired_eq hp T Q a,Weights.mean_scale,← mul_sub,abs_mul,abs_of_pos ha] at h
  rw [le_div_iff₀ ha,mul_comm]
  exact h


end Features

end Subthree
