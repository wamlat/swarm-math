import Subthree.CoarseSplitAction

/-! Induction on a dyadic upper bound for the input removes the pointwise restriction. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
namespace Sections
open Ent (action)
variable {p q : ℕ} {D H a : ℝ} {L : W → V → ℝ} {f g : V → ℝ}

def transferCost (a b H : ℝ) (p : ℕ) := 2^(p+1) * unitCost a b H p

lemma unit_nn : 0 ≤ unitCost a b H p := by unfold unitCost; positivity

lemma transfer_nn : 0 ≤ transferCost a b H p :=
  mul_nonneg (by positivity) unit_nn

lemma by_stage (ht : Weighted.Tests μ ν L a H) (ho : Weighted.Op μ ν L b)
    (ha : 0 < a) (hb : 0 ≤ b) (hp : 1 ≤ p) (he : Even p) (k : ℕ)
    (f : V → ℝ) (hf : ∀ v, |f v| ≤ 2^k) :
    out μ ν L p f ≤ transferCost a b H p * scale ν p f := by
  induction k generalizing f with
  | zero =>
    have hsmall : (fun v => small (f v)) = f := by
      funext v
      unfold small
      rw [ite_eq_left ((hf v).trans (by norm_num))]
    have hs := small_action ht ho ha hb hp f
    rw [hsmall] at hs
    apply hs.trans
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left unit_nn (one_le_pow₀ (by norm_num))) (Real.sqrt_nonneg _)
  | succ k ih =>
    apply (split_output μ ν L he f).trans
    apply le_trans _ (combine_tail p (unit_nn (a := a) (b := b) (H := H)) ν f)
    exact mul_le_mul_of_nonneg_left (add_le_add (small_action ht ho ha hb hp f)
      (mul_le_mul_of_nonneg_left (ih _ (fun v => tail_level (hf v))) (by positivity)))
        (by positivity)

end Sections

end Subthree.Frob.Residual.Retain
