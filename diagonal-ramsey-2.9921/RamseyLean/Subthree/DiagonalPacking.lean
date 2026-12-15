import Subthree.RemainingSpace

/-! The energy budget bounds the number of cuts with large diagonal signal. -/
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

structure Packed (A : Matrix (I × J) K ℝ) (p : Fin m → Matrix I I ℝ)
    (l : Fin m → Matrix J J ℝ) (d η : ℝ) : Prop where
  left : Blocks p d
  right : Blocks l d
  large : ∀ j, η*d < ‖kron (p j) (l j)*A‖^2

def Packable (A : Matrix (I × J) K ℝ) (d η : ℝ) (m : ℕ) : Prop :=
  ∃ (p : Fin m → Matrix I I ℝ) (l : Fin m → Matrix J J ℝ), Packed A p l d η

lemma Packed.lower (h : Packed A p l d η) :
    m*(η*d) ≤ ∑ j, ‖kron (p j) (l j)*A‖^2 := by
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun j _ => (h.large j).le

lemma Packed.count (h : Packed A p l d η) (hd : 0 < d) (he : 0 < η) :
    (m:ℝ) ≤ ‖A‖^2/(η*d) :=
  (le_div_iff₀ (by positivity)).mpr (h.lower.trans ((h.left.prod h.right).bessel univ A))

lemma terminal (A : Matrix (I × J) K ℝ) (hd : 0 < d) (he : 0 < η) :
    ∃ m, Packable A d η m ∧ ¬ Packable A d η (m+1) := by
  by_contra! hr
  have hh (m : ℕ) : Packable A d η m := by
    induction m with
    | zero =>
      exact ⟨Fin.elim0,Fin.elim0,
        ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,
        ⟨fun i => i.elim0,fun i => i.elim0,fun i => i.elim0⟩,fun i => i.elim0⟩
    | succ m ih => exact hr m ih
  obtain ⟨m,hm⟩ := exists_nat_gt (‖A‖^2/(η*d))
  obtain ⟨p,l,h⟩ := hh m
  exact hm.not_ge (h.count hd he)


end Middle

end Localize

end Residual

end Subthree.Frob
