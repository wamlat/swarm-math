import Subthree.SignalIdentity

/-! The auxiliary law gives a simultaneous one-sided estimate over
all labels. The row and column arrays need only satisfy box bounds
and a row sum condition. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Ent Weighted Coins
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f r : W → I → ℝ}
  {d : V → I → ℝ} {b B δ C D a : ℝ} {n k m : ℕ}

theorem signal_test (T : Trial) (h : ProductBound μ ν L b)
    (hc : μ.mean (fun i => ν.mean (L i)) = 0)
    (hf : ∀ i l, 0 ≤ f i l) (ht : ∀ i, ∑ l, f i l*T.p ≤ 1)
    (hB : 0 ≤ B) (hb : ∀ i l, f i l ≤ B)
    (h0 : ∀ y l, 0 ≤ d y l) (h1 : ∀ y l, d y l ≤ 1) :
    ν.mean (fun y => ∑ l, signal μ L (fun i l => f i l * T.p) y l * d y l) ≤
      b * (2+log (1+B) + ν.mean (fun y => ∑ l, 2*T.p*d y l ^ 2)) := by
  classical
  have hh := h.auxiliary (law T.base I) (a := fun i => score T.p (f i))
    (d := fun y => T.shift (d y)) (t := fun y => (log (1+B) + ∑ l, 2*T.p*d y l^2) + 1)
    (fun i => score_nn (hf i) (ht i)) (fun y => T.shift_nn (h0 y) (h1 y))
    (fun i y => T.entropy (hf i) (ht i) hB (hb i) (h0 y) (h1 y))
  simp only [T.first] at hh
  rw [← paired (q := d) hc]
  refine hh.trans_eq ?_
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_const,Weights.mean_const]
  ring

omit [Fintype V] [Fintype I] in
lemma signal_scale (μ : Weights W) (L : W → V → ℝ) (f : W → I → ℝ)
    (a : ℝ) (y : V) (l : I) :
    signal μ L (fun i j => a * f i j) y l = a * signal μ L f y l := by
  simp only [signal,mul_left_comm (L _ _) a,Weights.mean_scale,mul_neg]

end Subthree.Labels
