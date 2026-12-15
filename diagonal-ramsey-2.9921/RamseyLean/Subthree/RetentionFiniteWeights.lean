import Subthree.RetentionLevel

/-! At the predicted scale the operator growth and the small coefficient pairings cancel exactly. -/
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

def transferLoss (μ : ∀ i, Weights (W i)) (P : Level W) (x : ∀ i, W i → Vec (K i))
    (Z : Event W → Seq (Cols K)) (i : ℕ) (ρ : Weights (V i)) (w : W i → ℝ)
    (u : P.Label → V i → Vec (I i)) (z : P.Label → V i → Vec (J i))
    (D : P.Label → Matrix (Shape (I i) (J i) p q) (K i) ℝ) :=
  (finiteSplit μ P i).law.mean fun a => ρ.mean fun v =>
    let y := (D a)ᵀ * coefficient p q (u a v) (z a v)
    let σ := condition μ (P.event a) i
    |σ.mean (fun r => w r * ⟪x i r,y⟫) - σ.mean w * ⟪(Z (P.event a)).val i,y⟫|

lemma transfer_bound (P : Level W) (ρ : Weights (V i)) (w : W i → ℝ)
    (u : P.Label → V i → Vec (I i)) (z : P.Label → V i → Vec (J i))
    (D : P.Label → Matrix (Shape (I i) (J i) p q) (K i) ℝ)
    {m : ℝ} (hn : 0 < m) (hc : 0 ≤ C) (hb : 0 ≤ b)
    (hd : ∀ a, Op (D a) (b * √(m^(p+q))))
    (hu : ∀ a, pairMoment ρ m (u a) p ≤ C^2) (hz : ∀ a, pairMoment ρ m (z a) q ≤ C^2)
    (he : (finiteSplit μ P i).law.mean (fun a => ‖discrepancy μ P x Z i w a‖) ≤ ε) :
    transferLoss μ P x Z i ρ w u z D ≤ b * √C * ε := by
  apply ((finiteSplit μ P i).transfer ρ u z (fun _ => x i)
    (fun a => (Z (P.event a)).val i) w D hn hc hd hu hz).trans
  change b * √(m^(p+q)) * (finiteSplit μ P i).law.mean
    (fun a => ‖discrepancy μ P x Z i w a‖) * √(C/m^(p+q)) ≤ _
  rw [Real.sqrt_div hc]
  have hp := Real.sqrt_pos_of_pos (pow_pos hn (p+q))
  apply le_trans _ (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ b * √C))
  exact le_of_eq (by field_simp)

end Subthree.Frob.Residual.Retain
