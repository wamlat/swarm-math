import Subthree.RunPositionRest

/-! On a binary pair of lists the weighted sum is the actual sum over matched positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

omit [Fintype W] in
lemma Bits.match_weight (hf : Bits f) (hg : Bits g) (w : W × W) (l : I) :
    f w.1 l * g w.2 l = if l ∈ matchSet f g w then 1 else 0 := by
  simp only [mem_matchSet,score]
  rcases hf w.1 l with h|h <;> rcases hg w.2 l with e|e <;> simp [h,e]

omit [Fintype W] in
lemma Bits.weighted (hf : Bits f) (hg : Bits g) (w : W × W) (K : I → ℝ) :
    ∑ l, f w.1 l * g w.2 l * K l = ∑ l ∈ matchSet f g w, K l := by
  simp_rw [hf.match_weight hg w]
  simp [ite_mul]

lemma onHits_binary (μ : Weights W) (hf : Bits f) (hg : Bits g) (K : I → W → W → ℝ) :
    onHits μ f g K = (Wick.squared μ).mean
      (fun w => ∑ l ∈ matchSet f g w, K l w.1 w.2) := by
  unfold onHits
  exact congrArg _ (funext fun w => hf.weighted hg w (fun l => K l w.1 w.2))

end Subthree.Labels
