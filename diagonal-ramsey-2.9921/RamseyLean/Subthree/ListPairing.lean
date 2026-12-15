import Subthree.ListDrift

/-! Combine the prediction and displacement estimates before optimizing parameters. -/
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

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

variable {N B : ℝ} {u₀ : (Fin n → W) → Vec J} {y₀ : (Fin n → W) → Vec I}
  {T : Coeff (Fin n → W) J I} {P : Finset ℕ}

def signal (μ : Weights W) (x : W → Vec I) (y : (Fin n → W) → Vec I) :=
  (draws n μ).mean fun i => ⟪sumVec x i,y i⟫

lemma Source.prediction (hx : Source μ x N c C) (h : Balanced (draws n μ) R₀)
    (hi : information (draws n μ) R₀ ≤ a) :
    energy (draws n μ) (predicted h (sumVec x)) ≤ (a+n^2*C)/c := by
  rw [le_div_iff₀' hx.rate]
  exact (sum_information h x c).trans
    (add_le_add hi (mul_le_mul_of_nonneg_left hx.moment (sq_nonneg _)))

theorem Source.pairing (hx : Source μ x N c C) (hn : (n:ℝ) ≤ N)
    (h : Changes y₀ u₀ T P) (hl : 0 < ℓ) (hr : 0 < r) (hs : r < 1) :
    signal μ x y₀ ^ 2 ≤
      2*((fee (Fintype.card J) (energy (draws n μ) u₀) ℓ r+n^2*C)/c)*energy (draws n μ) y₀ +
      4*((C+C/c)*(n*N))*charge (draws n μ) ℓ T P := by
  obtain ⟨R₀,hb,hi,hd⟩ := h.couple (draws n μ) hl hr hs
  have hu := hx.prediction hb hi
  have hv := hx.sum hn
  apply (pair_cost hb (sumVec x) y₀).trans
  apply add_le_add
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu zero_le_two)
      (energy_nonneg _ _)
  have he := mul_le_mul (mul_le_mul_of_nonneg_left hv zero_le_two) hd
    (show 0 ≤ displacement hb y₀ from (coupling hb).mean_nonneg fun _ => sq_nonneg _)
    (mul_nonneg zero_le_two ((energy_nonneg _ _).trans hv))
  exact he.trans_eq (by ring)


end Coupling

end Subthree.Frob
