import Subthree.BulkPhase

/-! A weighted cosine inequality with a penalty that scales with the total column weight. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

def bill (h A : ℝ) := 6 + 2*h + 2*(4*A^2+π^2)

lemma bill_nonneg (hh : 0 ≤ h) (A : ℝ) : 0 ≤ bill h A := by
  unfold bill
  positivity

theorem cosine (hp : Ent.ProductBound μ ν L b) (hs : Ent.Density σ μ h)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) D) (hd : 0 ≤ D)
    (hu : ∀ i, ‖u i‖ ≤ C) (hq : ∀ y, ‖q y‖ ≤ 1) :
    ν.mean (fun y => g y * σ.mean (fun i => L i y * (1 + cos ⟪u i,q y⟫ / 2))) ≤
      b * (D + ν.mean g * bill h C) := by
  have ha := Averaging.density_support hs
  have hk := Weighted.Pivot.relative hs ha
  have hm : σ.mean (fun i => Signs.lengthSq (angle (u i))) ≤ 4*C^2+π^2 := by
    apply σ.mean_le
    intro i
    rw [angle_length]
    gcongr
    exact hu i
  apply weight hg hd
  intro S _
  have H := Signs.sine_class hp ha S (le_rfl : (0:ℝ) ≤ 0)
    (fun i => angle (u i)) (V₀ := fun y => phase (q y)) (fun y => phase_length (hq y))
  simp only [pair,neg_zero,exp_zero,mul_zero,add_zero] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ hp.pos.le
  apply add_le_add_right
  apply ν.mean_mono
  intro y
  unfold bill
  split
  · linarith only [hk,hm]
  exact le_rfl


end Bulk

end Subthree
