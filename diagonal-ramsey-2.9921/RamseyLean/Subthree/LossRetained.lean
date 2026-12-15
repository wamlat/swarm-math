import Subthree.LossMass

/-! An arbitrary per-label set of columns gives both a score identity and a one-sided estimate for the retained score. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  [DecidableEq V] {a : I → Finset V} {b r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {η c : ℝ}

def remainingScore (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (a : I → Finset V)
    (l : I) (i j : W) :=
  Weighted.gram ν L r i j - removed ν L r a l i j

omit [Fintype W] [Fintype I] in
lemma remain_eq (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (a : I → Finset V)
    (l : I) (i j : W) :
    remainingScore ν L r a l i j = masked ν L r (a l)ᶜ i j :=
  loss_compl ν L r _ i j

def keepWeight (a : I → Finset V) (y : V) (l : I) : ℝ := if y ∈ a l then 0 else 1

omit [Fintype W] [Fintype I] in
lemma remaining_column (ν : Weights V) (L : W → V → ℝ) (r : ℝ) (a : I → Finset V) :
    remainingScore ν L r a = columnScore ν L (keepWeight a) r := by
  funext l i j
  rw [remain_eq,masked_mean,columnScore]
  congr 2
  funext y
  by_cases h : y ∈ a l <;> simp [keepWeight,h]

lemma TransferTest.retain_lower (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hr : n/r ∈ Set.Icc (0:ℝ) 1) (a : I → Finset V) :
    -signCost n k m b B C D ≤ onHits μ f g (remainingScore ν L r a) := by
  rw [remaining_column]
  exact h.score hf hg (fun _ _ => by unfold keepWeight; split <;> simp) hr

end Subthree.Labels
