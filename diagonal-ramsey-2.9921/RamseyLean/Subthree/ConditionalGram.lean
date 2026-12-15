import Subthree.CellExponent

/-! Trace estimate for a rectangular kernel after averaging its rows on cells. -/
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

def smooth (μ : Weights W) (z : W → W) (R : W → V → ℝ) (i : W) (y : V) :=
  (law μ z i).mean (fun j => R j y)

omit [DecidableEq W] in
lemma diagonal (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (hr : 0 < r) :
    ν.mean (fun y => (μ.mean (fun j => R j y))^2) =
      r * μ.avg (Weighted.gram ν R r) := by
  have he (y : V) : (μ.mean (fun j => R j y))^2 =
      μ.mean (fun i => μ.mean (fun j => R i y * R j y)) := by
    simp only [Weights.mean_scale,Weights.mean_right,pow_two]
  simp only [he,Weights.avg_rows]
  unfold Weighted.gram Weighted.comp Weighted.flip
  rw [ν.mean_comm μ (fun y i => μ.mean fun j => R i y * R j y)]
  simp_rw [fun i => ν.mean_comm μ (fun y j => R i y * R j y)]
  simp only [Weights.mean_scale,mul_inv_cancel_left₀ hr.ne']

lemma trace_energy (h : Weighted.ExpRows μ (Weighted.gram ν R r) a H)
    (ha : 0 < a) (hh : 0 < H) (hr : 0 < r) (z : W → W) :
    μ.mean (fun i => Weighted.energy ν (smooth μ z R i)) ≤ r * ((log H + info μ z)/a) := by
  simp only [Weighted.energy,smooth,diagonal _ ν R hr,Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (two_inside h ha hh z) hr.le


end Partition

end Quad
end Subthree.Frob
