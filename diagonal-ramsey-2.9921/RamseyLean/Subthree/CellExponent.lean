import Subthree.SubgaussianPartition

/-! The exponential row bound controls the mean kernel entry over two draws from a cell of known mass. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {p H : ℝ} {X : W → W → ℝ}

lemma row_inside (h : Weighted.ExpRows μ X a H) (ha : 0 < a) (hh : 0 < H)
    (z : W → W) {i : W} (hi : 0 < μ.mass i) (j : W) :
    a * (law μ z i).mean (X j) ≤ log H - log (weight μ z i) := by
  have hp := weight_positive hi z
  rw [← Real.log_div hh.ne' hp.ne',Real.le_log_iff_exp_le (div_pos hh hp),
    ← Weights.mean_scale]
  apply (exp_mean _ _).trans
  have hu := cost_inside z hi (f := fun k => exp (a*|X j k|)) (fun _ => (exp_pos _).le)
  refine le_trans ?_ ((le_div_iff₀' hp).mpr (hu.trans (h j)))
  exact (law μ z i).mean_mono fun k =>
    exp_monotone (mul_le_mul_of_nonneg_left (le_abs_self _) ha.le)

theorem two_inside (h : Weighted.ExpRows μ X a H) (ha : 0 < a) (hh : 0 < H)
    (z : W → W) :
    μ.mean (fun i => (law μ z i).avg X) ≤ (log H + info μ z)/a := by
  rw [le_div_iff₀' ha,← Weights.mean_scale,info,← μ.mean_const (log H),← Weights.mean_add]
  refine μ.mean_except fun i hi => ?_
  rw [Weights.avg_rows,← Weights.mean_scale,← sub_eq_add_neg]
  exact (law μ z i).mean_le (row_inside h ha hh z hi)


end Partition

end Quad
end Subthree.Frob
