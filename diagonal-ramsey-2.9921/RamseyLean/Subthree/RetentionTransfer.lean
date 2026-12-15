import Subthree.RetentionContraction

/-! Cellwise moment transfer for weighted rows, uniform over the multiplier common to all columns. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

variable {p q : ℕ}

lemma test_error (μ : Weights W) (x : W → Vec K) (w : W → ℝ) (z u : Vec K) :
    μ.mean (fun i => w i * ⟪x i,z⟫) - μ.mean w * ⟪u,z⟫ =
      ⟪moment μ x w - μ.mean w • u,z⟫ := by
  rw [inner_sub_left,real_inner_smul_left,real_inner_comm z (moment μ x w),moment_test]
  simp only [real_inner_comm z]

theorem Split.transfer (P : Split μ A) (ν : Weights V)
    (x : A → V → Vec I) (y : A → V → Vec J)
    (r : A → W → Vec K) (u : A → Vec K) (w : W → ℝ)
    (D : A → Matrix (Shape I J p q) K ℝ)
    (hn : 0 < n) (hc : 0 ≤ C) (hd : ∀ a, Op (D a) b)
    (hx : ∀ a, pairMoment ν n (x a) p ≤ C^2) (hy : ∀ a, pairMoment ν n (y a) q ≤ C^2) :
    P.law.mean (fun a => ν.mean fun v =>
      |(P.part a).mean (fun i => w i * ⟪r a i,(D a)ᵀ * coefficient p q (x a v) (y a v)⟫) -
        (P.part a).mean w * ⟪u a,(D a)ᵀ * coefficient p q (x a v) (y a v)⟫|) ≤
      b * P.law.mean (fun a => ‖moment (P.part a) (r a) w - (P.part a).mean w • u a‖) *
        √(C/n^(p+q)) := by
  simp only [test_error]
  exact contracted_average P.law ν x y
    (fun a => moment (P.part a) (r a) w - (P.part a).mean w • u a) D hn hc hd hx hy

end Subthree.Frob.Residual.Retain
