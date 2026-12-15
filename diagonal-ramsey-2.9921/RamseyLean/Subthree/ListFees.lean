import Subthree.ListRatio

/-! Bound the dimension and energy terms in the information fee separately. -/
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
namespace Schedule
variable (h : Schedule n N s L₀ m)
include h

lemma dimension_cost (hB : 0 ≤ B) (hD : 0 ≤ d) (hd : d ≤ B*N^2*L₀^6) :
    d*(-log (1-ratio L₀)) ≤ (8*B)*(n*N/s) := by
  have hp := h.level_pos
  have hn := h.size
  have ht := pow_le_pow_left₀ hn.le h.long 2
  calc
    _ ≤ B*N^2*L₀^6*(2*ratio L₀) :=
      (mul_le_mul_of_nonneg_left h.complement_log hD).trans
        (mul_le_mul_of_nonneg_right hd (mul_nonneg zero_le_two h.ratio_pos.le))
    _ ≤ B*(2*n*L₀)^2*L₀^6*(2*ratio L₀) := by
      have := h.ratio_pos
      gcongr
    _ = (8*B)*n^2 := by unfold ratio; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h.square (by positivity)

lemma norm_cost (hb : 0 ≤ b) (he : b ≤ B*(n*N)) :
    b/(s^2)*(-log (ratio L₀)) ≤ (16*B*(m+1))*(n*N/s) := by
  have hp := h.pos
  have hn := h.size
  calc
    _ ≤ b/s^2*(16*(m+1)*s) :=
      mul_le_mul_of_nonneg_left h.ratio_log (by positivity)
    _ ≤ B*(n*N)/s^2*(16*(m+1)*s) := by gcongr
    _ = _ := by field_simp

lemma fee_bound (hB : 0 ≤ B) (hD : 0 ≤ d) (hd : d ≤ B*N^2*L₀^6)
    (hb : 0 ≤ b) (he : b ≤ B*(n*N)) :
    fee d b (s^2) (ratio L₀) ≤ (8*B+16*B*(m+1)+1)*(n*N/s) := by
  have hu : 1 ≤ n*N/s := (one_le_pow₀ h.count).trans h.square
  unfold fee
  rw [add_mul,add_mul,one_mul]
  exact add_le_add (add_le_add (h.dimension_cost hB hD hd) (h.norm_cost hb he)) hu


end Schedule

end Coupling

end Subthree.Frob
