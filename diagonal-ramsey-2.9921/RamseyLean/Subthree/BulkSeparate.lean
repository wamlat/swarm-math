import Subthree.WitnessCentered

/-! A single separated test with an auxiliary pivot controls the change between the two squares. -/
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

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

lemma separate_sum (hp : Pietsch.Control σ ν γ L b) (hk : 0 ≤ K) (hd : 0 ≤ D)
    {F : W → W → ℝ} {G : W → V → ℝ}
    (hf : ∀ v i, |F v i| ≤ K) (hg : ∀ v y, |G v y| ≤ D)
    (he : ∀ i, 0 < σ.mass i → ∀ y,
      E i y = ρ.mean fun v => F v i * (L i y * G v y)) :
    -(K*b*D) ≤ avg σ ν E := by
  have h : -(K*b*D) ≤ ρ.mean
      (fun v => σ.mean fun i => F v i * Ent.action ν L (G v) i) := by
    rw [← ρ.mean_const (-(K*b*D))]
    exact ρ.mean_mono fun v => (abs_le.mp (separated hp hk hd (hf v) (hg v))).1
  apply h.trans_eq
  rw [ρ.mean_comm σ]
  apply Ent.eq_mean σ
  intro i hi
  simp_rw [Ent.action,← Weights.mean_scale ν]
  rw [ρ.mean_comm ν]
  exact Ent.eq_mean _ fun y _ => (he i hi y).symm

lemma score_diff (σ : Weights W) (ν : Weights V) (L : W → V → ℝ) (f : W → ℝ)
    (g : V → ℝ) (X Y : W → V → ℝ) :
    score σ ν L f g X - score σ ν L f g Y =
      avg σ ν (fun i y => g y * (f i * (L i y * (X i y)^2)) -
        g y * (f i * (L i y * (Y i y)^2))) := by
  simp only [score_avg,avg,Weights.mean_sub]


end Bulk

end Subthree
