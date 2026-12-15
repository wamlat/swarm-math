import Subthree.WeakSections

/-! Choose the strength threshold after fixing the interpolation scale. -/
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
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable [DecidableEq H] [Nonempty H] {E : I ↪ H} {F : J ↪ H}
  {v : W → Vec J} {u₀ : W → Vec K} {C₀ : ℝ} {G : ℕ → ℝ}

variable (h : Localize.Prepared μ x y n D ξ K₁)

def threshold (K L : ℝ) := 1/((1+K^2)*L)

lemma threshold_pos (K : ℝ) {L : ℝ} (hl : 0 < L) : 0 < threshold K L := by
  unfold threshold
  positivity

lemma scale_large (hd : 1 ≤ D) (K : ℝ) : 1 ≤ scale D K :=
  hd.trans ((le_max_left _ _).trans (le_max_left _ _))

lemma threshold_cost (hd : 1 ≤ D) {L : ℝ} (hl : 0 < L) (hn : 0 < n) (K : ℝ) :
    smallPrice K (n*threshold K L) ≤ scale D K*n/L := by
  have he : 0 ≤ n*threshold K L := (mul_pos hn (threshold_pos _ hl)).le
  have hh : (1+K^2)*(n*threshold K L) = n/L := by
    have hp : 0 < 1+K^2 := by positivity
    unfold threshold
    field_simp
  have ht := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scale_large hd K) hn.le) hl.le
  rw [one_mul] at ht
  apply le_trans _ (hh.trans_le ht)
  rw [smallPrice,add_mul,one_mul]
  exact max_le (le_add_of_nonneg_right (mul_nonneg (sq_nonneg _) he)) (le_add_of_nonneg_left he)

end Fork

end Localize

end Residual

end Subthree.Frob
