import Subthree.CycleScale

/-! Each selected regression block pays for a constant and its own projection of the fourth moment. -/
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

def blockPrice (D B C : ℝ) := 1+B^8*cyclePrice D B + lossPrice D B C

lemma block_price (hD : 0 ≤ D) (hC : 0 ≤ C) : 0 ≤ blockPrice D B C := by
  have hr := zero_le_one.trans (removal_price (B := B) hC)
  have hh := cycle_price D B
  unfold blockPrice lossPrice
  positivity

theorem Sample.estimate (h : Sample μ z x y A n D B k)
    (hs : IsProj S₀) (hu : A*S₀ = A) (hz : Fourth μ z n C)
    (hC : 0 ≤ C) (ha : 0 < a) (ha' : a ≤ 1) (hv : Middle.scale n k ≤ a^64) :
    ‖A‖^2 ≤ a*n*(blockPrice D B C+B^8*(n/k)*‖array μ z*S₀‖^2) := by
  classical
  obtain ⟨F,G,hf,hg,ht,hl⟩ := h.compress hz hC ha ha' hv
  have he : (kron F G*A)*S₀ = kron F G*A := by rw [Matrix.mul_assoc,hu]
  have hm := h.cycle_bound hf hg ht (by positivity)
  have hr := (h.cycle_signal hf hg).trans
    (mul_le_mul_of_nonneg_left (array_projection hs he) (by positivity))
  have hi := cycle_scale (cycle_price D B) h.pos h.dimension hm ha hr
  exact (hl.trans (add_le_add_left ((div_le_iff₀ h.pos).mp hi) _)).trans_eq
    (by unfold blockPrice; ring)


end Middle

end Localize

end Residual

end Subthree.Frob
