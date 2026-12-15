import Subthree.CliquePatternTail

/-! Bound the total mass of a set on which every vertex has small red degree. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

def rate (p d : ℝ) := -log (1-p) + log (1+p) - 16*d*log p

lemma exact_loss (hp : 0 < p) (d c : ℝ) (N : ℕ) :
    exp (-c*N) * lossScale p d N * countBound p N =
      exp ((rate p d - c)*N - log p) := by
  unfold lossScale countBound cardBound rate
  rw [← exp_add,← exp_log (show 0 < 1+p by positivity),← exp_nat_mul,
    log_exp,← exp_add,← exp_add]
  congr 1
  ring

lemma low_red (hb : C.Bad W N N) (hp : 0 < p) (hu : p < 1) (hd : 0 < d)
    (ha : ∀ x, μ.mass x ≤ exp (-c*N)) (ht : exp (-c*N) ≤ d)
    (hs : exp ((rate p d - c)*N - log p) ≤ 1/4)
    (hw : ∀ x ∈ W, degree C true μ x ≤ d) :
    mass μ W ≤ 1/2 := by
  obtain ⟨Q,hq⟩ := largest C W
  have hn := hb.1.pos
  have hv : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  apply (pattern_weighted C W Q μ hn hp hu hd ha).trans
  have h₁ := mul_le_mul_of_nonneg_left (hq.pattern_sum hb hp hu)
    (mul_nonneg (exp_pos (-c*N)).le (show 0 ≤ lossScale p d N from (exp_pos _).le))
  rw [exact_loss hp] at h₁
  have h₂ := hq.missing_bound hb hd.le (fun x => (ha x).trans ht) hw
  have h₃ := div_le_div_of_nonneg_right h₂ (by positivity : 0 ≤ (N:ℝ)*(8*d))
  rw [show (N:ℝ)*(2*d)/(N*(8*d)) = 1/4 by field_simp; ring] at h₃
  linarith only [h₁,h₃,hs]

end ES

end Subthree
