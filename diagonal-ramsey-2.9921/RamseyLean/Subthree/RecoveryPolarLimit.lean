import Subthree.RecoveryAveraged

/-! Mean squared convergence in the mixed polar comparison follows from three orders on a common hierarchy. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Cells
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open _root_.Matrix
variable {I J K W V : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {p q i : ℕ} {n : ℕ → ℕ} {C b ε δ : ℝ}
  {x : ∀ i, W i → Vec (K i)} {Z : Event W → Seq (Cols K)} {L : ℕ → Level W}
variable [∀ i, DecidableEq (W i)] [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
  {y : ∀ i, W i → Vec (I i)} {z : ∀ i, W i → Vec (J i)}

def AccurateGram (μ : ∀ i, Weights (W i))
    (y : ∀ i, W i → Vec (I i)) (z : ∀ i, W i → Vec (J i))
    (n : ℕ → ℕ) (δ : ℝ) (L : ℕ → Level W) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ i in U,
    ∀ R : Coordinates (finiteSplit μ (L l) i) (y i) (z i) (n i) δ, deltaLoss (L l) R < ε

theorem accurateGram (hd : 0 < δ) (hy : Quad.Family μ n y)
    (hs : ∀ (A : Type) [Fintype A] [DecidableEq A] [Nonempty A], Standard A μ y z n δ L) :
    AccurateGram μ y z n δ L := by
  obtain ⟨k,b,hy⟩ := hy
  intro ε he
  have hc : 0 < 2+2*(|b|/δ) := by positivity
  filter_upwards [hs Unit (ε/3/(2+2*(|b|/δ))) (by positivity),
    hs (Option Bool) (ε/6) (by positivity),hs Corners ε he] with l hl hm hn
  filter_upwards [hy,hl,hm,hn] with i hi ha hb hd' R
  have hz := mul_lt_mul_of_pos_left (ha R (fun _ _ => 1) (by simp)) hc
  rw [mul_div_cancel₀ _ hc.ne'] at hz
  apply (deltaLoss_bound (L l) R (abs_nonneg b) (fun w =>
    (hi.length w).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)))).trans_lt
  linarith only [hz,hb R (fun _ _ => 1) (by simp),hd' R (fun _ _ => 1) (by simp),he]

end Subthree.Frob.Residual.Retain
