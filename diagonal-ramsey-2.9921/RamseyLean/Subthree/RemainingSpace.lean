import Subthree.BlockRemoval

/-! An unused subspace of the orthogonal complement can be added as one more block. -/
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

variable {p : Fin m → Matrix I I ℝ} {l : Fin m → Matrix J J ℝ}

variable [DecidableEq I]

def rest (p : Fin m → Matrix I I ℝ) : Matrix I I ℝ := 1-∑ i, p i

lemma Blocks.rest (hp : Blocks p d) : IsProj (Middle.rest p) := (hp.sum univ).compl

lemma Blocks.cost (hp : Blocks p d) : (1-Middle.rest p).trace ≤ m*d := by
  simpa only [Middle.rest,sub_sub_cancel,card_univ,Fintype.card_fin] using hp.total univ

lemma Blocks.annihilate (hp : Blocks p d) (i : Fin m) :
    p i * Middle.rest p = 0 := by
  rw [Middle.rest,Matrix.mul_sub,Matrix.mul_one,Matrix.mul_sum,sum_eq_single i]
  · rw [(hp.proj i).square,sub_self]
  · exact fun j _ hj => hp.orth i j (Ne.symm hj)
  simp

lemma Blocks.extend (hp : Blocks p d) (hf : IsProj F) (ht : F.trace ≤ d)
    (he : Middle.rest p * F = F) : Blocks (prepend F p) d := by
  have h₁ (i : Fin m) : p i * F = 0 := by
    exact (congrArg (p i * ·) he.symm).trans
      (by rw [← Matrix.mul_assoc,hp.annihilate,Matrix.zero_mul])
  have h₂ (i : Fin m) := (hp.proj i).reverse hf (h₁ i)
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [prepend,Fin.cons_zero] using hf
    | succ i => simpa only [prepend,Fin.cons_succ] using hp.proj i
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [prepend,Fin.cons_zero] using ht
    | succ i => simpa only [prepend,Fin.cons_succ] using hp.rank i
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,Fin.succ_inj,h₁,h₂,
      ne_eq,not_true_eq_false,IsEmpty.forall_iff,implies_true]
  exact hp.orth _ _


end Middle

end Localize

end Residual

end Subthree.Frob
