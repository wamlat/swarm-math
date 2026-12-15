import Subthree.LossCorners

/-! It suffices to control all binary restrictions on each side, at a cost of a factor of four. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma hits_from_left (hu : ∀ i l, |u i l| ≤ f i l)
    (h : ∀ p : W → I → Prop, |onHits μ (takeRow f p) v K| ≤ d) :
    |onHits μ u v K| ≤ 2*d := by
  obtain ⟨p,q,hp⟩ := hits_corner μ v K hu
  exact hp.trans (by linarith only [(abs_le.mp (h p)).2,(abs_le.mp (h q)).1])

lemma bound_from_rows (h : ∀ p q : W → I → Prop,
    |onHits μ (takeRow f p) (takeRow g q) K| ≤ d) :
    FactorBound μ f g K (4*d) := by
  intro u v hu hv
  rw [show 4*d = 2*(2*d) by ring]
  apply hits_from_left hu
  intro p
  rw [hits_flip]
  apply hits_from_left hv
  intro q
  rw [← hits_flip]
  exact h p q

end Subthree.Labels
