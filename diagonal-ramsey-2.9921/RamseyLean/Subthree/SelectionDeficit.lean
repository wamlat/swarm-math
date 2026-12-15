import Subthree.RunMaskedDeficit

/-! Selecting rows of high pivot mean preserves a positive excess, using only the average negative part of the score. -/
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
lemma high_rows_mass (he : 0 < ξ) (hd : 0 ≤ D) (hf : ∀ w, f w ≤ 1)
    (hg : μ.mean (fun w => max (-g w) 0) ≤ ξ)
    (h : D + 4*ξ ≤ μ.mean (fun w => f w - g w)) :
    ξ ≤ mass μ (high univ f ξ) := by
  have hu := truncate μ univ f he.le hf
  rw [mass_univ,mul_one,one_mul] at hu
  have ht := μ.mean_mono (fun w => show f w - g w ≤ f w + max (-g w) 0 by
    rw [sub_eq_add_neg]; exact add_le_add le_rfl (le_max_left _ _))
  rw [Weights.mean_add] at ht
  change μ.mean f ≤ _ at hu
  linarith only [h,ht,hu,hg,hd,he]

lemma high_rows_keep (he : 0 < ξ) (hd : 0 ≤ D)
    (hg : μ.mean (fun w => max (-g w) 0) ≤ ξ)
    (h : D + 4*ξ ≤ μ.mean (fun w => f w - g w)) :
    D+2*ξ ≤ (cutLaw μ (high univ f ξ)).mean (fun w => f w - g w) := by
  let B := high univ f ξ
  have hw (w : W) : f w-g w ≤ (if w ∈ B then f w-g w else 0) + ξ + max (-g w) 0 := by
    split
    · linarith only [he,le_max_right (-g w) 0]
    next hn =>
      have hl : f w < ξ := by simpa [B,high] using hn
      linarith only [hl,le_max_left (-g w) 0]
  have ht := μ.mean_mono hw
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_const] at ht
  have hh : μ.mean (fun w => if w ∈ B then f w-g w else 0) =
      mass μ B * (cutLaw μ B).mean (fun w => f w-g w) := by
    rw [← cut_test]
    simp [Weights.mean,mul_ite]
  rw [hh] at ht
  by_contra! hl
  have hm : 0 < mass μ B := by
    by_contra! h0
    rw [le_antisymm h0 (mass_nn μ B),zero_mul] at ht
    linarith only [h,ht,hg,he,hd]
  have hl' := mul_lt_mul_of_pos_left hl hm
  have hz := mul_le_of_le_one_left (by positivity : 0 ≤ D+2*ξ) (mass_le μ B)
  linarith only [h,ht,hl',hz,hg,he]


end Averaging

end Subthree
