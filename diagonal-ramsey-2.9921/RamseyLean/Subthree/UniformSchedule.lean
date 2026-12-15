import Subthree.TwoSupports

/-! Choose the constants for both spectral thresholds independently of the finite spaces. -/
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

def Schedule (D K₁ M B ξ C ε : ℝ) :=
  ∃ γ τ r : ℝ, 0 < γ ∧ 0 < τ ∧ 0 < r ∧
    γ = ξ^3/(M*(K₁*D)^2) ∧ 2*K₁^4*(K₁^5*D*√M) ≤ τ*(γ/2) ∧
    r = rowLevel D K₁ τ M B (γ/4) ∧
    C = allowance (γ/4/2) K₁ r ∧ ε = signal (γ/4/2) K₁ τ

theorem schedule (hd : 0 < D) (hk : 0 < K₁) (hm : 0 < M) (hξ : 0 < ξ) (B : ℝ) :
    ∃ C ε, 0 < C ∧ 0 < ε ∧ Schedule D K₁ M B ξ C ε := by
  let γ := ξ^3/(M*(K₁*D)^2)
  have hg : 0 < γ := by unfold γ; positivity
  let t := 2*K₁^4*(K₁^5*D*√M)/(γ/2)
  have ht : 0 < t := by unfold t; positivity
  let r := rowLevel D K₁ t M B (γ/4)
  have hr : 0 < r := div_pos (by positivity) (rowRate_pos (by positivity) _ _)
  refine ⟨_,_,allowance_pos (show 0 < γ/4/2 by positivity) hk hr,
    signal_pos (show 0 < γ/4/2 by positivity) hk ht,γ,t,r,hg,ht,hr,rfl,?_,rfl,rfl,rfl⟩
  exact (div_mul_cancel₀ _ (show γ/2 ≠ 0 by positivity)).symm.le


end Localize

end Residual

end Subthree.Frob
