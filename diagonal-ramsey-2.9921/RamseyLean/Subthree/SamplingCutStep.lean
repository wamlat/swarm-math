import Subthree.SamplingCutBound

/-! Multiplication by one pivot increment preserves the cut estimate with a fixed cost. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

variable {W Y : Type} [Fintype W] [Fintype Y]
  {η : Weights W} {ν : Weights Y} {A : W → Y → ℝ} {T : V → W → Y → ℝ}
  {law : Weights (Fin (k*m) → V)} {r s : Fin k}

variable {L X : W → Y → ℝ} {p f : W → ℝ} {g : Y → ℝ}
  {γ : Weights Y} {w : V → W → ℝ} {H : V → Y → ℝ} {B C : ℝ}

omit [Fintype V] in
lemma Cut.bump (h : Cut η ν L X b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : ∀ v i, |w v i| ≤ B) (hH : ∀ v y, |H v y| ≤ C) (v : V) :
    Cut η ν L (fun i y => term w H v i y * X i y) ((B*C+1)*b) := by
  intro p f g a d hp ha hd hf hg
  have he : value η ν (weight L f g) (fun i y => term w H v i y * X i y) =
      value η ν (weight L (fun i => f i*w v i) (fun y => g y*H v y)) X -
      value η ν (weight L f g) X := by
    rw [value,value,value,← Weights.mean_sub]
    refine Ent.eq_mean _ fun i _ => ?_
    rw [← Weights.mean_sub]
    exact Ent.eq_mean _ fun y _ => by unfold weight term; ring
  have hf' (i) : |f i*w v i| ≤ a*B*p i := by
    rw [abs_mul,mul_right_comm a B]
    exact mul_le_mul (hf i) (hw v i) (abs_nonneg _) (mul_nonneg ha (hp i).1)
  have hg' (y) : |g y*H v y| ≤ d*C := by
    rw [abs_mul]
    exact mul_le_mul (hg y) (hH v y) (abs_nonneg _) hd
  rw [he]
  apply (abs_sub _ _).trans
  apply (add_le_add (h hp (mul_nonneg ha hB) (mul_nonneg hd hC) hf' hg')
    (h hp ha hd hf hg)).trans_eq
  ring


end Sampling

end Subthree
