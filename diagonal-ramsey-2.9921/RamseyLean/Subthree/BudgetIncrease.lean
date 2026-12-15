import Subthree.ProcessScale

/-! A single larger constant can be used for all of the list bounds. -/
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

variable {L₀ : ℝ}

lemma Budget.mono (hb : Budget μ N B L₀ m y₀ u₀ T P)
    (hn : 0 ≤ N) (hl : 0 ≤ L₀) (h : B ≤ d) :
    Budget μ N d L₀ m y₀ u₀ T P := by
  have he := mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ n*N)
  exact ⟨hb.nonneg.trans h,hb.dimension.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg N)) (by positivity)),
    hb.input.trans he,hb.output.trans he,hb.degree,
    hb.coefficients.trans (div_le_div_of_nonneg_right he hl),hb.changes⟩

lemma Accurate.mono (ha : Accurate μ N B L₀ x y y₀) (hl : 0 ≤ L₀) (h : B ≤ d) :
    Accurate μ N d L₀ x y y₀ :=
  ha.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg _)) hl)

lemma Witness.mono (ha : Witness μ N B L₀ n m x y)
    (hn : 0 ≤ N) (hl : 0 ≤ L₀) (h : B ≤ d) :
    Witness μ N d L₀ n m x y := by
  obtain ⟨J,_,y₀,u₀,T,P,hb,he⟩ := ha
  exact ⟨J,_,y₀,u₀,T,P,hb.mono hn hl h,he.mono hl h⟩

end Coupling

end Subthree.Frob
