import Subthree.SelectedMass

/-! Sum the projections onto a spectral interval using the joint regression operator bound. -/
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

lemma slice_energy {A : Matrix J I ℝ} (hp : IsProj P)
    (hh : (Aᵀ*A-b • P).PosSemidef) (X : Matrix L I ℝ) :
    b*‖X*P‖^2 ≤ ⟪Xᵀ,Aᵀ*A*Xᵀ⟫ := by
  have he := positive_energy hh Xᵀ
  rw [Matrix.sub_mul,Matrix.smul_mul,inner_sub_right,real_inner_smul_right,sub_nonneg,
    ← block_energy hp,← hp.symm,← Matrix.transpose_mul,Matrix.frobenius_norm_transpose] at he
  exact he

lemma joint_budget {T : K → Matrix J I ℝ} {p : K → Matrix I I ℝ}
    (hp : ∀ j, IsProj (p j)) (hh : ∀ j, ((T j)ᵀ*T j-b • p j).PosSemidef)
    (ho : Op (∑ j, (T j)ᵀ*T j) K₁) (X : Matrix L I ℝ) :
    b*(∑ j, ‖X*p j‖^2) ≤ K₁*‖X‖^2 := by
  rw [mul_sum]
  apply (sum_le_sum (s := univ) fun j _ => slice_energy (hp j) (hh j) X).trans
  rw [← inner_sum,← Matrix.sum_mul,real_inner_comm]
  apply (inner_le _ _).trans
  exact (mul_le_mul_of_nonneg_right (ho Xᵀ) (norm_nonneg _)).trans_eq
    (by rw [Matrix.frobenius_norm_transpose,sq,mul_assoc])

def interval (d : ℝ) := Set.Ioc (1/(2*d)) (1/d)

lemma interval_budget [DecidableEq I] [DecidableEq J] {T : K → Matrix J I ℝ}
    (s : ∀ j, Spectrum (T j) 1) (hd : 0 < d) (ho : Op (∑ j, (T j)ᵀ*T j) K₁)
    (X : Matrix L I ℝ) :
    ∑ j, ‖X*sliceProj (s j) (interval d)‖^2 ≤ 2*d*(K₁*‖X‖^2) := by
  have he := joint_budget (fun j => slice_projection (s j) (interval d))
    (fun j => slice_order (s j) (b := 1/(2*d)) (fun _ hi => hi.1.le)) ho X
  rwa [one_div,inv_mul_le_iff₀ (by positivity)] at he


end Middle

end Localize

end Residual

end Subthree.Frob
