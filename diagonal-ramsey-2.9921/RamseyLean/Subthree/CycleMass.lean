import Subthree.CubicAction

/-! Bessel's inequality applied to the cubic map controls the squared mass of the four-cycle coefficients. -/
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

open Quad (flatten vectorize)
variable {U : Matrix (I × J) K ℝ} {v : Vec J} {u : Vec I}

def cycle (U : Matrix (I × J) K ℝ) := cubic U*U

def cyclePrice (D B : ℝ) := (1+D*B^2)^2*B^4

lemma cycle_price (D B : ℝ) : 0 ≤ cyclePrice D B := by
  unfold cyclePrice
  positivity

theorem Sample.cycle_bound (h : Sample μ z x y A n D B k) (hf : IsProj F)
    (hg : IsProj G) (hs : Stable A F G k η) (ha : 0 ≤ η) :
    ‖cycle (kron F G*A)‖^2 ≤ n*(cyclePrice D B*η/k) := by
  obtain ⟨R₀,hi⟩ := h.iso
  rw [cycle,← Matrix.mul_assoc]
  apply (h.fit.bessel hi h.pos _).trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  apply le_trans _ (Weights.mean_const μ _).le
  apply μ.mean_mono
  intro i
  rw [Matrix.mul_assoc,kron_product]
  apply (h.cubic_bound hf hg hs ha _ _).trans
  have h₁ := (proj_left hf _).trans (h.first i)
  have h₂ := (proj_left hg _).trans (h.last i)
  have hb := (norm_nonneg _).trans h₁
  calc
    _ ≤ (1+D*B^2)^2*η/k*B^2*B^2 := by gcongr
    _ = _ := by unfold cyclePrice; ring


end Middle

end Localize

end Residual

end Subthree.Frob
