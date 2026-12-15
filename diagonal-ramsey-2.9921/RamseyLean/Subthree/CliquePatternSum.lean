import Subthree.CliqueClassBound

/-! Sum over all missing-edge patterns by the binomial product identity. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

def countBound (p : ℝ) (N : ℕ) := cardBound p N * (1+p)^N

omit [Fintype V] in
theorem Largest.pattern_sum (h : Largest C W Q) (hb : C.Bad W N N)
    (hp : 0 < p) (hu : p < 1) :
    ∑ x ∈ W, patternWeight p (misses C Q x).card ≤ countBound p N := by
  have he := sum_fiberwise_of_maps_to (s := W) (t := Q.powerset) (g := misses C Q)
    (fun x _ => mem_powerset.mpr (misses_sub C Q x)) (fun x => patternWeight p (misses C Q x).card)
  rw [← he]
  apply (sum_le_sum (fun S hs => h.subtotal (mem_powerset.mp hs) hb.1 hp hu)).trans
  rw [← mul_sum]
  have hf := prod_one_add (f := fun _ : V => p) Q
  simp only [prod_const] at hf
  rw [← hf,countBound]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact pow_le_pow_right₀ (le_add_of_nonneg_right hp.le) (hb.2 Q h.sub h.mono).le

end ES

end Subthree
