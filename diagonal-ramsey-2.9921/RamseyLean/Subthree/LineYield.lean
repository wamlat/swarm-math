import Subthree.LineOverlap

/-! Truncation retains at least half the expected total prediction weight. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma pick_yield (p : Weights A) (g : (Fin d → A) → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hg' : ∀ x, g x ≤ 1)
    (hu : ∀ x i, (p.mean fun y => g (Function.update x i y)) ≤ C)
    (hc : 0 ≤ C) (ht : (↑t : ℝ)^d*C ≤ 1/2) :
    (↑t : ℝ)^d / 2 * (draws d p).mean g ≤
      (batches d t p).mean (fun x => min 1 (∑ q, g (pick x q))) := by
  let P := batches d t p
  let G (q : Fin d → Fin t) x := g (pick x q)
  let B := (draws d p).mean g
  have hb : 0 ≤ B := Weights.mean_nonneg _ hg
  let _ : DecidableEq (Fin d → Fin t) := fun _ _ => Classical.propDecidable _
  have hq (q : Fin d → Fin t) :
      P.mean (fun x => G q x * ∑ r ∈ univ.erase q, G r x) ≤ B * (1/2) := by
    simp only [mul_sum]
    rw [Coupling.mean_sum _ _ (fun r x => G q x * G r x)]
    calc
      _ ≤ ∑ _r ∈ univ.erase q, B * C := sum_le_sum fun r hr =>
        pick_overlap p (mem_erase.mp hr).1.symm g hg hu
      _ ≤ ∑ _r : Fin d → Fin t, B * C := sum_le_sum_of_subset_of_nonneg
          (subset_univ _) fun _ _ _ => mul_nonneg hb hc
      _ = B * (t^d * C) := by
        simp [nsmul_eq_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hb
  refine le_trans ?_ (P.mean_mono fun x => capped_sum
    (f := fun q => G q x) (fun _ => hg _) (fun _ => hg' _))
  rw [Weights.mean_sub,Coupling.mean_sum _ _ G,← Residual.Flat.sum_mean P
    (fun x q => G q x * ∑ r ∈ univ.erase q, G r x)]
  have hm (q : Fin d → Fin t) : P.mean (G q) = B := pick_marginal p q g
  have hl := sum_le_sum (s := univ) fun q _ => hq q
  simp only [hm,sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_pow] at hl ⊢
  linarith

end Subthree.Labels
