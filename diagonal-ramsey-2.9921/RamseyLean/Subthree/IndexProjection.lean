import Subthree.GraphTailCases

/-! Keep just the coordinates above a spectral threshold and count the resulting dimensions. -/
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

abbrev keep (d : I → ℝ) (δ : ℝ) := {i : I // δ < d i}

def inclusion (d : I → ℝ) (δ : ℝ) : keep d δ ↪ I :=
  ⟨Subtype.val,Subtype.val_injective⟩

variable [DecidableEq I]

lemma inclusion_gram (d : I → ℝ) (δ : ℝ) :
    (slot (inclusion d δ))ᵀ*slot (inclusion d δ) =
      Matrix.diagonal (fun i => sharp δ (d i)) := by
  let e := inclusion d δ
  ext i j
  by_cases hj : δ < d j
  · let a : keep d δ := ⟨j,hj⟩
    have he : e a = j := rfl
    have hh := Padded.read e (slot e)ᵀ i a
    rw [he,Matrix.transpose_apply] at hh
    change ((slot e)ᵀ*slot e) i j = _
    rw [hh,slot,Matrix.of_apply,he,Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst i; simp [sharp,hj]
    simp [hij,Ne.symm hij]
  have he (a : keep d δ) : inclusion d δ a ≠ j := by
    intro ha
    exact hj (ha ▸ (show δ < d (inclusion d δ a) from a.property))
  rw [Padded.outside _ _ _ he,Matrix.diagonal_apply]
  unfold sharp
  split
  · next he => subst i; simp [hj]
  · rfl

lemma thin_card (q : Axes I) (d : I → ℝ) (δ : ℝ) :
    (Fintype.card (keep d δ) : ℝ) = (q.mat fun i => sharp δ (d i)).trace := by
  classical
  rw [q.trace]
  simp only [sharp,← sum_filter,sum_const,nsmul_eq_mul,mul_one,keep]
  exact congrArg Nat.cast (Fintype.card_subtype (fun i => δ < d i))


end Localize

end Residual

end Subthree.Frob
