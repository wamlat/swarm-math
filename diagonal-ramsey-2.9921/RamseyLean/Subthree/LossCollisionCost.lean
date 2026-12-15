import Subthree.LossSpectralList

/-! An explicit estimate with a free spectral threshold for the maximum shared mass at distinct groups. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}
open scoped Matrix.Norms.Frobenius
variable {t : ℝ} {X : Matrix W I ℝ}

def collisionCost (m : ℕ) (B C D d δ t : ℝ) (n : ℕ) :=
  |pairLevel n| * (massBound m D + massBound (responseWidth m t (surcharge δ) d)
    (responseConstant B t (surcharge δ) d)) +
    2 * (C*D*surcharge δ*(B*(massBound m D/t^2)))

theorem collision_cost (ht : TransferTest μ ν L b B)
    (h : Signs.Bounds ν μ (Weighted.flip L) n b d)
    (hf : Family μ f n k C) (hg : Family μ g n m D) (hd : 0 < δ) (hp : 0 < t) :
    (Wick.squared μ).mean (maxShared ν f g (highColumns μ L g δ) n
      (freePair (peak μ f g n) n)) ≤ collisionCost m B C D d δ t n := by
  obtain ⟨X,hx,he⟩ := list_cut hg hp
  exact maxShared_mean hf hg (spectral_list ht h hg hd hp hx) hd (spectral_error ht he)

end Subthree.Labels
