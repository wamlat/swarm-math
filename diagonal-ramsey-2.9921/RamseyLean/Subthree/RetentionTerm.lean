import Subthree.RetentionMomentBound

/-! The matrix estimate for an arbitrary mixed higher term with tensor powers on the column side. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}

variable {p q : ℕ}

def term (P : Split μ A) (x : A → W → Vec (Shape I J p q))
    (u : A → V → Vec I) (z : A → V → Vec J) (w : W) (v : V) :=
  ⟪x (P.tag w) w,coefficient p q (u (P.tag w) v) (z (P.tag w) v)⟫

theorem term_top (P : Split μ A) (ν : Weights V)
    (x : A → W → Vec (Shape I J p q)) (u : A → V → Vec I) (z : A → V → Vec J)
    {N : A → Matrix (Shape I J p q) (Shape I J p q) ℝ}
    (hk : 2 ≤ p+q) (hn : 1 ≤ n) (hb : 0 ≤ b) (hc : 0 ≤ C) (ho : ∀ a, Op (N a) b)
    (hx : P.law.mean (fun a => ‖Quad.cov (P.part a) (x a) (fun _ => 1)-N a‖) ≤ δ*n^(p+q))
    (hu : ∀ a, pairMoment ν n (u a) p ≤ C^2) (hz : ∀ a, pairMoment ν n (z a) q ≤ C^2) :
    Top (encode μ ν (term P x u z)) (n^2) (C * (δ + b/n)) :=
  P.high_order ν x (fun a v => coefficient p q (u a v) (z a v)) hk hn hb hc ho hx
    fun a => coefficient_bound (zero_lt_one.trans_le hn) hc (hu a) (hz a)

end Subthree.Frob.Residual.Retain
