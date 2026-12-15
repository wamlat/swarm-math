import Subthree.RetentionTerm

/-! Signed column multipliers transfer a tensor error to mean absolute errors for measurements, including contracted indices. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

variable {p q : ℕ}

lemma coefficient_test {x : V → Vec I} {y : V → Vec J}
    (hn : 0 < n) (hc : 0 ≤ C)
    (hx : pairMoment ν n x p ≤ C^2) (hy : pairMoment ν n y q ≤ C^2)
    (w : Vec (Shape I J p q)) :
    ν.mean (fun v => |⟪w,coefficient p q (x v) (y v)⟫|) ≤
      ‖w‖ * √(C/n^(p+q)) := by
  apply (average_test ν (fun v => coefficient p q (x v) (y v)) w).trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (coefficient_bound hn hc hx hy))
    (norm_nonneg _)

theorem contracted_average (ρ : Weights A) (ν : Weights V)
    (x : A → V → Vec I) (y : A → V → Vec J)
    (u : A → Vec K) (D : A → Matrix (Shape I J p q) K ℝ)
    (hn : 0 < n) (hc : 0 ≤ C) (hd : ∀ a, Op (D a) b)
    (hx : ∀ a, pairMoment ν n (x a) p ≤ C^2) (hy : ∀ a, pairMoment ν n (y a) q ≤ C^2) :
    ρ.mean (fun a => ν.mean fun v =>
      |⟪u a,(D a)ᵀ * coefficient p q (x a v) (y a v)⟫|) ≤
        b * ρ.mean (fun a => ‖u a‖) * √(C/n^(p+q)) := by
  rw [← Weights.mean_scale,← Weights.mean_right]
  apply ρ.mean_mono
  intro a
  simp only [← move_left]
  exact (coefficient_test hn hc (hx a) (hy a) (D a * u a)).trans
    (mul_le_mul_of_nonneg_right (hd a (u a)) (Real.sqrt_nonneg _))

end Subthree.Frob.Residual.Retain
