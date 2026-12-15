import Subthree.LocalWitness

/-! Adding a small projection to a family on the remaining space preserves orthogonality. -/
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

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

structure Ranges (μ : Weights W) (x : W → Vec I) (F : Matrix I I ℝ)
    (L₁ : Fin m → Matrix I I ℝ) (n C : ℝ) : Prop where
  small : ∀ j, SmallRange μ x F (L₁ j) n C
  disjoint : ∀ i j, i ≠ j → L₁ i * L₁ j = 0

def prepend (P : Matrix I I ℝ) (L₁ : Fin m → Matrix I I ℝ) :
    Fin (m+1) → Matrix I I ℝ := Fin.cons P L₁

lemma Ranges.prepend_one (hs : Ranges μ x (F-P) L₁ n C) (hf : IsProj F)
    (hp : SmallRange μ x F P n C) : Ranges μ x F (prepend P L₁) n C := by
  have h₁ (i : Fin m) : P * L₁ i = 0 := by
    calc
      _ = P*((F-P)*L₁ i) := by rw [(hs.small i).sub]
      _ = 0 := by
        rw [← Matrix.mul_assoc,Matrix.mul_sub,reverse_support hf hp.proj hp.sub,
          hp.proj.square,sub_self,Matrix.zero_mul]
  have h₂ (i : Fin m) : L₁ i * P = 0 := by
    simpa only [Matrix.transpose_mul,hp.proj.symm,(hs.small i).proj.symm,
      Matrix.transpose_zero] using congrArg transpose (h₁ i)
  constructor
  · intro i
    cases i using Fin.cases with
    | zero => simpa only [prepend,Fin.cons_zero] using hp
    | succ i =>
      simpa only [prepend,Fin.cons_succ] using
        (hs.small i).nested (remainder_support hf hp.sub)
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases <;>
    simp only [prepend,Fin.cons_zero,Fin.cons_succ,Fin.succ_inj,h₁,h₂,
      ne_eq,not_true_eq_false,IsEmpty.forall_iff,implies_true]
  exact hs.disjoint _ _


end Localize

end Residual

end Subthree.Frob
