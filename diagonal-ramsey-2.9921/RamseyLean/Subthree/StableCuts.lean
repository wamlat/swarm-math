import Subthree.RemovalScale

/-! The total dimension lost on either side is at most a constant times the scale parameter times n. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

variable [DecidableEq I] [DecidableEq J]

structure Cuts (A : Matrix (I × J) K ℝ) (F : Matrix I I ℝ) (G : Matrix J J ℝ)
    (d η c : ℝ) : Prop where
  first : IsProj F
  last : IsProj G
  left : (1-F).trace ≤ c
  right : (1-G).trace ≤ c
  stable : Stable A F G d η

theorem Restricted.cuts (hf : Restricted μ n z x y A)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B) (hn : 0 < n) (hd : 0 < d)
    (ho : Op A (√(1/d))) (hz : Fourth μ z n C) (hC : 0 ≤ C)
    (ha : 0 < a) (ha' : a ≤ 1) (hu : scale n d ≤ a^64) :
    ∃ F G, Cuts A F G d (a^8) (removalPrice B C*a*n) := by
  obtain ⟨m,⟨p,l,h⟩,ht⟩ := terminal A hd (by positivity : 0 < a^8)
  have hh := h.bound hf hx hy hn hd ho hz hC (by positivity)
  have hc := (div_le_iff₀ hn).mp (cut_cost ha ha' (scale_pos hn hd).le hu hC hh)
  exact ⟨_,_,h.left.rest,h.right.rest,h.left.cost.trans hc,h.right.cost.trans hc,h.stop ht⟩


end Middle

end Localize

end Residual

end Subthree.Frob
