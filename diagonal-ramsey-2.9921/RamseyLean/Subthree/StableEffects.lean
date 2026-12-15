import Subthree.PairedTests

/-! Two successive projection tests give the required bound for a pair of rectangular contractions. -/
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

variable {S₁ : Matrix L I ℝ} {T₁ : Matrix V J ℝ}

lemma Stable.left (h : Stable A F G k η) (hk : 0 < k) (ha : 0 ≤ η)
    (hf : IsProj F) (hs : Effect F S₁ k M b) (hb : 0 ≤ b) :
    Tests G k ((1+M)*η*b^2/k) (onRight A (S₁ᵀ*S₁)) := by
  classical
  intro Q hq he ht
  rw [div_mul_cancel₀ _ (by positivity : (k:ℝ) ≠ 0)]
  have hl : Tests F k η (onLeft A Q) := by
    intro P hp hu hv
    rw [projection_energy A hp hq]
    exact h P Q hp hq hu he hv ht
  exact hl.gram (fun P hp => (sq_nonneg _).trans_eq (projection_energy A hp hq).symm)
    hk ha hf hs hb

lemma Stable.pair (h : Stable A F G k η) (hk : 0 < k) (ha : 0 ≤ η) (hm : 0 ≤ M)
    (hf : IsProj F) (hg : IsProj G) (hs : Effect F S₁ k M b) (hb : 0 ≤ b)
    (ht : Effect G T₁ k M c) (hc : 0 ≤ c) :
    ‖kron S₁ T₁*A‖^2 ≤ (1+M)^2*η/k*b^2*c^2 := by
  classical
  have hn (Q : Matrix J J ℝ) (hq : IsProj Q) : 0 ≤ onRight A (S₁ᵀ*S₁) Q := by
    have hh := kron_energy A S₁ Q
    rw [hq.gram] at hh
    exact (sq_nonneg _).trans_eq hh.symm
  rw [← kron_energy]
  exact ((h.left hk ha hf hs hb).gram hn hk (by positivity) hg ht hc).trans_eq (by ring)


end Middle

end Localize

end Residual

end Subthree.Frob
