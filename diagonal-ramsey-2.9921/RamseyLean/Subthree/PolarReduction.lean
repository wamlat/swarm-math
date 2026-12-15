import Subthree.ProductPrice

/-! Reduce a uniform polar estimate to one uniform square test with explicit moment requirements. -/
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

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

open Padded (slot)
variable {k l : ℕ}

def Polar (μ : Weights W) (x : W → Vec I) (l : ℕ) (C B q D η : ℝ) :=
  ∀ {J K : Type} [Fintype J] [Fintype K] (y : W → Vec J) (z : W → Vec K),
    Quad.Fit μ y l C B → (l:ℝ)^4*gramMoment μ y 8 ≤ B →
    (∀ i, ‖z i‖ ≤ q) → Variance μ z (D/l) → (l:ℝ)*triple μ x y z ≤ η

theorem polar_reduction (hc : 0 ≤ C) (hb : 0 ≤ B) (hd : 0 ≤ D) (hm : 0 ≤ M)
    (he : 0 < η) (q : ℝ) :
    ∃ A E ε : ℝ, 1 ≤ A ∧ 0 ≤ E ∧ 0 < ε ∧
    ∀ {W I : Type} [Fintype W] [Fintype I] {μ : Weights W} {x : W → Vec I} {l : ℕ},
      gramMoment μ x 4 ≤ M → gramMoment μ x 8 ≤ M →
      SquareTest μ x l A E ε → Polar μ x l C B q D η := by
  obtain ⟨δ,ε,A,hδ,he',ha,hl⟩ := pair_parameters he (mul_nonneg hd (sq_nonneg q))
    q (M+B) (M+B)
  refine ⟨C+A,8*(B+(M+B)),ε,by linarith,by positivity,he',?_⟩
  intro W I _ _ μ x l hx₄ hx₈ h J K _ _ y z hy hy₈ hz hv
  rw [← product_pair]
  exact weak_test (test_product h hy hc (zero_le_one.trans ha)) hy.power ha
    (price_eight hx₈ hy₈) (price_four hx₄ hy.fourth) hδ hl z hz
    (bounded_second hy.power hd hz hv)


end Localize

end Residual

end Subthree.Frob
