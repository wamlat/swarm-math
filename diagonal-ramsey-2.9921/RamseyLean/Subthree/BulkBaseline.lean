import Subthree.BulkCosine

/-! Bounded row and column tests against the restricted kernel. -/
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

lemma separated (hp : Pietsch.Control σ ν γ L b) (hk : 0 ≤ K) (hd : 0 ≤ D)
    (hf : ∀ i, |f i| ≤ K) (hg : ∀ y, |g y| ≤ D) :
    |σ.mean (fun i => f i * Ent.action ν L g i)| ≤ K*b*D := by
  have hb := hp.pos
  have hf' : Weighted.energy σ f ≤ K^2 :=
    σ.mean_le fun i => sq_le_sq.mpr ((hf i).trans (le_abs_self _))
  have hg' : Weighted.energy γ g ≤ D^2 :=
    γ.mean_le fun y => sq_le_sq.mpr ((hg y).trans (le_abs_self _))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs,mul_pow,mul_pow,mul_assoc (K^2)]
  exact (Variation.cs σ f _).trans (mul_le_mul hf'
    ((hp.test g).trans (mul_le_mul_of_nonneg_left hg' (sq_nonneg _)))
    (Weighted.energy_nn _ _) (sq_nonneg _))

lemma baseline (hp : Ent.Restricted μ ν L p δ c) (hs : Ent.Density σ μ h)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) D) (hd : 0 ≤ D) :
    |ν.mean (fun y => g y * σ.mean (fun i => L i y))| ≤ Pietsch.price p δ c h * D := by
  obtain ⟨γ,hγ⟩ := Pietsch.restricted hp hs
  have h' := separated hγ (f := fun _ => 1) zero_le_one hd (by simp)
    (g := g) (fun y => (abs_of_nonneg (hg y).1).trans_le (hg y).2)
  simp only [one_mul,Ent.action] at h'
  rw [σ.mean_comm ν (fun i y => L i y * g y)] at h'
  simpa only [Weights.mean_right,mul_comm (g _)] using h'


end Bulk

end Subthree
