import Subthree.RunRegularBlocks

/-! Treat a bounded product of two separate rows as a scalar offset on the conditional space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}

lemma mask_level (f : Mask W) (hf : Sees p f.f) (b : Bool) :
    ∃ u : Types p → ℝ, Measurable u ∧
      ∀ x, Tendsto (sampled (row b f.f) x) U (𝓝 (u (project p x))) := by
  obtain ⟨u,hu,ht⟩ := hf.recovers b
  obtain ⟨M,hm⟩ := f.bound
  exact ⟨u,hu,fun x => ht x ⟨M,hm.mono fun i hi => hi (chooseRow b (x.val i))⟩⟩

lemma mask_product (f g : Mask W) (hf : Sees p f.f) (hg : Sees p g.f) :
    ∃ u : Types p → ℝ, Measurable u ∧ ∀ x : Point (Pair W),
      Tendsto (fun i => f.f i (x.val i).1 * g.f i (x.val i).2) U (𝓝 (u (project p x))) := by
  obtain ⟨v,hv,ht⟩ := mask_level f hf true
  obtain ⟨w,hw,hs⟩ := mask_level g hg false
  exact ⟨_,hv.mul hw,fun x => (ht x).mul (hs x)⟩

end Subthree.Frob.Loeb
