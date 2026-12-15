import Subthree.PolynomialCharge

/-! A symmetric coupling for polynomial differences with explicit information and mean-square bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable {x : W → Vec I} {y : W → Vec J} {z : W → Vec K}

variable {T : Coeff W I J} {P : Finset ℕ}

def Changes (y : W → Vec J) (x : W → Vec I) (T : Coeff W I J) (P : Finset ℕ) :=
  ∀ i j, y j-y i = variation x T P i j-variation x T P j i

def charge (μ : Weights W) (ℓ : ℝ) (T : Coeff W I J) (P : Finset ℕ) :=
  ∑ m ∈ P, weight ℓ m*μ.mean (fun i => ‖T m i‖^2)

lemma total_charge (μ : Weights W) (ℓ : ℝ) (T : Coeff W I J) (P : Finset ℕ) :
    ∑ a, ∑ j, bill μ ℓ T P a j = charge μ ℓ T P := by
  unfold bill charge Weights.mean
  simp only [mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  exact sum_congr rfl fun m _ => by rw [← mul_sum,← mul_sum,entry_sum]

def displacement (h : Balanced μ R) (y : W → Vec J) :=
  (coupling h).mean (fun p => ‖y p.2-y p.1‖^2)

lemma Changes.bound (h : Changes y x T P) (hl : 0 < ℓ)
    (z : PositiveRoot (gauss μ x ℓ)) :
    displacement (root_balanced z (gauss_diag μ x ℓ)) y ≤ 2*charge μ ℓ T P := by
  rw [← total_charge]
  exact coupled_change z (gauss_diag μ x ℓ) y (variation x T P) (bill μ ℓ T P) h
    (polynomial_charge μ x hl T P)

theorem Changes.couple (h : Changes y x T P) (μ : Weights W) (hl : 0 < ℓ)
    (hr : 0 < r) (hs : r < 1) :
    ∃ (R : Matrix W W ℝ) (hr : Balanced μ R),
      information μ R ≤ fee (Fintype.card I) (μ.mean fun i => ‖x i‖^2) ℓ r ∧
      displacement hr y ≤ 2*charge μ ℓ T P := by
  obtain ⟨z⟩ := positive_root (gauss_expansion μ x hl).positive
  exact ⟨z.S,root_balanced z (gauss_diag μ x ℓ),information_bound z hl hr hs,h.bound hl z⟩


end Coupling

end Subthree.Frob
