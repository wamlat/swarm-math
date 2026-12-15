import Subthree.OrthogonalBlocks

/-! Products of paired projections have a quadratic trace budget. -/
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

variable {p : L → Matrix I I ℝ} {l : L → Matrix J J ℝ}

lemma pair_proj (hp : IsProj P) (hq : IsProj Q) : IsProj (kron P Q) := by
  constructor
  · rw [kron_transpose,hp.symm,hq.symm]
  erw [← Matrix.mul_kronecker_mul,hp.square,hq.square]
  rfl

lemma trace_nonneg (hp : IsProj P) : 0 ≤ P.trace := (sq_trace hp) ▸ sq_nonneg _

lemma pair_trace (hp : IsProj P) (hq : IsProj Q) :
    (kron P Q).trace = P.trace * Q.trace := by
  rw [← sq_trace (pair_proj hp hq),← real_inner_self_eq_norm_sq,kron_inner,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,sq_trace hp,sq_trace hq]

omit [Fintype L] in
lemma Blocks.prod (hp : Blocks p d) (hl : Blocks l d) :
    Blocks (fun i => kron (p i) (l i)) (d^2) := by
  refine ⟨fun i => pair_proj (hp.proj i) (hl.proj i),?_,?_⟩
  · intro i
    rw [pair_trace (hp.proj i) (hl.proj i),sq]
    exact mul_le_mul (hp.rank i) (hl.rank i) (trace_nonneg (hl.proj i))
      ((trace_nonneg (hp.proj i)).trans (hp.rank i))
  intro i j hij
  erw [← Matrix.mul_kronecker_mul,hp.orth i j hij,Matrix.zero_kronecker]

omit [Fintype L] in
lemma Blocks.total (hp : Blocks p d) (t : Finset L) :
    (∑ i ∈ t, p i).trace ≤ t.card*d := by
  rw [Matrix.trace_sum]
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := t) (fun i _ => hp.rank i)


end Middle

end Localize

end Residual

end Subthree.Frob
