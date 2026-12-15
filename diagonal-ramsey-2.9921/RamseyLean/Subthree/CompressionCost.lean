import Subthree.TensorLoss

/-! A dimension estimate for both complements gives the loss of the selected spectral mass. -/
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

structure Sample (μ : Weights W) (z : W → Vec K) (x : W → Vec I) (y : W → Vec J)
    (A : Matrix (I × J) K ℝ) (n D B d : ℝ) : Prop where
  pos : 0 < n
  budget : 0 ≤ D
  dimension : 0 < d
  iso : ∃ R₀, Isotropic (analysis μ z) n R₀
  first : ∀ i, ‖x i‖ ≤ B
  last : ∀ i, ‖y i‖ ≤ B
  left : Variance μ x (D/n)
  right : Variance μ y (D/n)
  fit : Restricted μ n z x y A
  op : Op A (√(1/d))

def lossPrice (D B C : ℝ) := 2*D*B^2*removalPrice B C

variable [DecidableEq I] [DecidableEq J]

lemma Sample.loss (h : Sample μ z x y A n D B d)
    (hc : Cuts A F G d η (removalPrice B C*a*n)) :
    ‖A‖^2 - ‖kron F G*A‖^2 ≤ lossPrice D B C*a*n := by
  obtain ⟨R₀,hi⟩ := h.iso
  have hu := variance_energy h.left h.pos h.budget (1-F)
  have hv := variance_energy h.right h.pos h.budget (1-G)
  rw [sq_trace hc.first.compl] at hu
  rw [sq_trace hc.last.compl] at hv
  apply (h.fit.loss hi h.pos h.first h.last hc.first hc.last).trans
  have h₁ := hu.trans (mul_le_mul_of_nonneg_left hc.left h.budget)
  have h₂ := hv.trans (mul_le_mul_of_nonneg_left hc.right h.budget)
  exact (mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg B)).trans_eq
    (by unfold lossPrice; ring)

theorem Sample.compress (h : Sample μ z x y A n D B d) (hz : Fourth μ z n C)
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (hu : scale n d ≤ a^64) :
    ∃ F G, IsProj F ∧ IsProj G ∧ Stable A F G d (a^8) ∧
      ‖A‖^2 ≤ ‖kron F G*A‖^2 + lossPrice D B C*a*n := by
  obtain ⟨F,G,hc⟩ := h.fit.cuts h.first h.last h.pos h.dimension h.op hz hC ha ha' hu
  exact ⟨F,G,hc.first,hc.last,hc.stable,sub_le_iff_le_add'.mp (h.loss hc)⟩


end Middle

end Localize

end Residual

end Subthree.Frob
