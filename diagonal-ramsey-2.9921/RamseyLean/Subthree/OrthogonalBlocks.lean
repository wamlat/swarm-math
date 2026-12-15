import Subthree.FourthImages

/-! Energy of an arbitrary subcollection of disjoint blocks. -/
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

structure Blocks (p : L → Matrix I I ℝ) (d : ℝ) : Prop where
  proj : ∀ j, IsProj (p j)
  rank : ∀ j, (p j).trace ≤ d
  orth : ∀ i j, i ≠ j → p i*p j = 0

variable {p : L → Matrix I I ℝ}

lemma sq_trace (hp : IsProj P) : ‖P‖^2 = P.trace := by
  rw [← real_inner_self_eq_norm_sq,inner_trace,hp.symm,hp.square]

lemma block_energy (hp : IsProj P) (X : Matrix I K ℝ) : ‖P*X‖^2 = ⟪X,P*X⟫ := by
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,hp.symm,hp.square]

omit [Fintype L] in
lemma Blocks.sum (hp : Blocks p d) (t : Finset L) : IsProj (∑ j ∈ t, p j) := by
  constructor
  · simp only [Matrix.transpose_sum,fun i => (hp.proj i).symm]
  rw [Matrix.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [Matrix.mul_sum,sum_eq_single_of_mem j hj]
  · exact (hp.proj j).square
  · exact fun i _ hi => hp.orth j i (Ne.symm hi)

omit [Fintype L] in
lemma Blocks.energy (hp : Blocks p d) (t : Finset L) (X : Matrix I K ℝ) :
    ∑ j ∈ t, ‖p j*X‖^2 = ‖(∑ j ∈ t, p j)*X‖^2 := by
  rw [block_energy (hp.sum t),Matrix.sum_mul,inner_sum]
  exact sum_congr rfl (fun i _ => block_energy (hp.proj i) X)

omit [Fintype L] in
lemma Blocks.bessel (hp : Blocks p d) (t : Finset L) (X : Matrix I K ℝ) :
    ∑ j ∈ t, ‖p j*X‖^2 ≤ ‖X‖^2 := by
  rw [hp.energy]
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa using (hp.sum t).bound X) 2


end Middle

end Localize

end Residual

end Subthree.Frob
