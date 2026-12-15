import Subthree.SignalScaled

/-! The score estimate is uniform over rectangles in the two row variables. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins Filter
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a : V → I → ℝ} {b B δ C D : ℝ} {n k m : ℕ}

open Frob

lemma Family.times {u : W → ℝ} (hf : Family μ f n k C)
    (hu : ∀ w, u w ∈ Set.Icc (0:ℝ) 1) :
    Family μ (fun w l => u w * f w l) n k C :=
  Padded.dominated hf fun w l => ⟨mul_nonneg (hu w).1 (hf.nonneg w l),
    mul_le_of_le_one_left (hf.nonneg w l) (hu w).2⟩

theorem TransferTest.rectangle {s : ℝ} (h : TransferTest μ ν L b B)
    (hf : Family μ f n k C) (hg : Family μ g n m D) (hs : n / s ∈ Set.Icc (0:ℝ) 1)
    {u v : W → ℝ} (hu : ∀ w, u w ∈ Set.Icc (0:ℝ) 1)
    (hv : ∀ w, v w ∈ Set.Icc (0:ℝ) 1) :
    -signCost n k m b B C D ≤ (Wick.squared μ).mean (fun w =>
      u w.1 * v w.2 * (matchesAt f g w.1 w.2 * Weighted.gram ν L s w.1 w.2)) := by
  apply (h.match_score (hf.times hu) (hg.times hv) hs).trans_eq
  congr 1
  funext w
  rw [← mul_assoc]
  simp only [matchesAt,mul_sum,mul_mul_mul_comm (u _) (f _ _) (v _) (g _ _)]

end Subthree.Labels
