import Subthree.SelectionDensity

/-! A law on high columns retains the excess under every further change of law supported there. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

variable {ξ : ℝ}

omit [DecidableEq W] in
lemma density_support (h : Ent.Density σ μ a) : Ent.AC σ μ := by
  intro w hw
  by_contra! he
  exact (hw.trans_le (h.bound w)).not_ge (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le he)

lemma high_law (hd : 0 ≤ D) (he : 0 < ξ) (hm : 0 < M) (hf : ∀ w, f w ≤ M)
    (h : D + 5*ξ ≤ σ.mean f) (hs : Ent.Density σ μ a) :
    ∃ θ, Ent.Density θ μ (log (ξ/M)⁻¹ + a) ∧
      ∀ ρ, Ent.AC ρ θ → D+4*ξ ≤ ρ.mean f := by
  have hb := high_pivots hd he hm hf h
  have hp := div_pos he hm
  refine ⟨_,restricted_density hs hb hp,?_⟩
  intro ρ hρ
  rw [← ρ.mean_const (D+4*ξ)]
  exact ρ.mean_except (fun w hw => high_support (hp.trans_le hb) w (hρ w hw))

lemma high_row_law (hd : 0 ≤ D) (he : 0 < ξ) (hf : ∀ w, f w ≤ 1)
    (hg : σ.mean (fun w => max (-g w) 0) ≤ ξ)
    (h : D + 4*ξ ≤ σ.mean (fun w => f w - g w)) (hs : Ent.Density σ μ a) :
    ∃ ρ, Ent.Density ρ μ (log ξ⁻¹ + a) ∧
      (∀ w, 0 < ρ.mass w → ξ ≤ f w) ∧ D+2*ξ ≤ ρ.mean (fun w => f w-g w) := by
  have hb := high_rows_mass he hd hf hg h
  exact ⟨_,restricted_density hs hb he,high_support (he.trans_le hb),high_rows_keep he hd hg h⟩


end Averaging

end Subthree
