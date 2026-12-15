import Subthree.PairTransfer

/-! Choose the low spectral cutoff and both test parameters before the graph is specified. -/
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

lemma pair_parameters (he : 0 < η) (hc : 0 ≤ C) (q M D : ℝ) :
    ∃ δ ε B : ℝ, 0 < δ ∧ 0 < ε ∧ 1 ≤ B ∧
      √((ε+(M+2*(D/δ))/B)*C)+δ*q^2 ≤ η := by
  let δ := η/2/(1+q^2)
  let ε := (η/2)^2/(2*(1+C))
  have hd : 0 < δ := by unfold δ; positivity
  have hp : 0 < ε := by unfold ε; positivity
  have hl : δ*q^2 ≤ η/2 := by
    have hu : δ*(1+q^2) = η/2 := div_mul_cancel₀ _ (by positivity)
    linarith only [hu,hd]
  let B := max 1 ((M+2*(D/δ))/ε)
  have hb : 1 ≤ B := le_max_left _ _
  have hu : (M+2*(D/δ))/B ≤ ε := by
    rw [div_le_iff₀' (zero_lt_one.trans_le hb)]
    exact (div_le_iff₀ hp).mp (le_max_right 1 _)
  refine ⟨δ,ε,B,hd,hp,hb,?_⟩
  rw [← add_halves η]
  apply add_le_add _ hl
  apply Real.sqrt_le_iff.mpr
  have hh : ε*(2*(1+C)) = (η/2)^2 := div_mul_cancel₀ _ (by positivity)
  exact ⟨(half_pos he).le,by linarith only [hh,hp,mul_le_mul_of_nonneg_right hu hc]⟩

def WeakTest (μ : Weights W) (x : W → Vec I) (n q C η : ℝ) :=
  ∀ {J : Type} [Fintype J] (y : W → Vec J),
    (∀ i, ‖y i‖ ≤ q) → n*gramMoment μ y 2 ≤ C → n*kernelPair μ x y ≤ η

lemma weak_test (ht : RegularTest μ x n B M ε) (hn : 0 < n) (hb : 1 ≤ B)
    (hf : n^2*gramMoment μ x 4 ≤ M) (hx : n*gramMoment μ x 2 ≤ D)
    (hd : 0 < δ) (hl : √((ε+(M+2*(D/δ))/B)*C)+δ*q^2 ≤ η) :
    WeakTest μ x n q C η :=
  fun _ hy hc => (pair_transfer ht hn (zero_lt_one.trans_le hb) hf hx hc hy hd).trans hl


end Localize

end Residual

end Subthree.Frob
