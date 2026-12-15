import Subthree.DiagonalPacking

/-! No pair of small projections on the two remaining spaces carries a large block. -/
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

def Stable (A : Matrix (I × J) K ℝ) (F : Matrix I I ℝ) (G : Matrix J J ℝ)
    (d η : ℝ) : Prop :=
  ∀ (P : Matrix I I ℝ) (Q : Matrix J J ℝ), IsProj P → IsProj Q →
    F*P = P → G*Q = Q → P.trace ≤ d → Q.trace ≤ d → ‖kron P Q*A‖^2 ≤ η*d

variable [DecidableEq I] [DecidableEq J]

lemma Packed.stop (h : Packed A p l d η) (hs : ¬ Packable A d η (m+1)) :
    Stable A (rest p) (rest l) d η := by
  intro P Q hp hq hu hv ht hw
  by_contra! hh
  apply hs
  refine ⟨_,_,h.left.extend hp ht hu,h.right.extend hq hw hv,?_⟩
  intro i
  cases i using Fin.cases with
  | zero => simpa only [prepend,Fin.cons_zero] using hh
  | succ j => simpa only [prepend,Fin.cons_succ] using h.large j

omit [DecidableEq I] [DecidableEq J] in
lemma Packed.bound (h : Packed A p l d η) (hf : Restricted μ n z x y A)
    (hx : ∀ i, ‖x i‖ ≤ B) (hy : ∀ i, ‖y i‖ ≤ B) (hn : 0 < n) (hd : 0 < d)
    (ho : Op A (√(1/d))) (hz : Fourth μ z n C) (hC : 0 ≤ C) (he : 0 < η) :
    (η*(m*d/n))^4 ≤ B^8*(C*(scale n d^2 + 2*scale n d*(m*d/n))) := by
  have hr := hf.fourth h.left h.right hx hy hn hd ho hz hC
  rw [Fintype.card_fin] at hr
  apply le_trans _ hr
  apply pow_le_pow_left₀ (by positivity)
  exact le_trans (le_of_eq (by ring)) (div_le_div_of_nonneg_right h.lower hn.le)


end Middle

end Localize

end Residual

end Subthree.Frob
