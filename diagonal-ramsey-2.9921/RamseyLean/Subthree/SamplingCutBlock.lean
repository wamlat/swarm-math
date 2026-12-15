import Subthree.SamplingCutStep

/-! Average over one block while holding the other multipliers fixed. -/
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
lemma Cut.block (h : Cut η ν L X b) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : ∀ v i, |w v i| ≤ B) (hH : ∀ v y, |H v y| ≤ C)
    (ω : Weights (Fin m)) (r : Fin k) (v : Fin (k*m) → V) :
    Cut η ν L (fun i y => blockTerm ω (term w H) r v i y * X i y) ((B*C+1)*b) := by
  intro p f g a d hp ha hd hf hg
  let P := fun z i y => term w H (v (index r z)) i y * X i y
  have he : value η ν (weight L f g)
      (fun i y => blockTerm ω (term w H) r v i y * X i y) =
        ω.mean (fun z => value η ν (weight L f g) (P z)) := by
    rw [value_mean]
    unfold blockTerm Sampling.block factors P
    simp only [Weights.mean_right]
  rw [he]
  exact (Residual.Pivot.mean_abs _ _).trans (ω.mean_le fun z =>
    h.bump hB hC hw hH (v (index r z)) hp ha hd hf hg)


end Sampling

end Subthree
