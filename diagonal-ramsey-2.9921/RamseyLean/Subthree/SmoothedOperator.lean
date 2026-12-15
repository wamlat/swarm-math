import Subthree.ConditionalGram

/-! Averaging the output on any partition preserves the squared operator bound. Combining with the trace gives the Hilbert–Schmidt estimate. -/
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

lemma smooth_op (h : Weighted.Op μ ν R p) (z : W → W) :
    Weighted.Op μ ν (smooth μ z R) p := by
  intro f
  have he (i : W) : Ent.action ν (smooth μ z R) f i =
      (law μ z i).mean (Ent.action ν R f) := by
    simp only [Ent.action,smooth,← Weights.mean_right]
    exact ν.mean_comm (law μ z i) (fun y j => R j y * f y)
  apply le_trans _ (h f)
  unfold Weighted.energy
  rw [← preserve μ z (fun i => Ent.action ν R f i ^ 2)]
  apply μ.mean_mono
  intro i
  rw [he]
  exact Mixed.sq_mean (law μ z i) _

def normal (μ : Weights W) (R : W → V → ℝ) :=
  Weighted.comp μ (Weighted.flip R) R

omit [DecidableEq W] in
lemma normal_square (h : Weighted.Op μ ν R p) (hp : 0 < p) :
    ν.avg (fun y u => normal μ R y u ^ 2) ≤ p * μ.mean (fun i => Weighted.energy ν (R i)) := by
  rw [Weights.avg_columns]
  simp only [Weighted.energy]
  rw [μ.mean_comm ν (fun i y => R i y ^ 2),← Weights.mean_scale]
  exact ν.mean_mono fun y => h.adj hp (fun i => R i y)

theorem normal_bound (h : Weighted.ExpRows μ (Weighted.gram ν R r) a H)
    (hop : Weighted.Op μ ν R p) (hp : 0 < p) (ha : 0 < a) (hh : 0 < H) (hr : 0 < r)
    (z : W → W) :
    ν.avg (fun y u => normal μ (smooth μ z R) y u ^ 2) ≤ p * (r * ((log H + info μ z)/a)) :=
  (normal_square (smooth_op hop z) hp).trans
    (mul_le_mul_of_nonneg_left (trace_energy h ha hh hr z) hp.le)

end Partition

end Quad
end Subthree.Frob
