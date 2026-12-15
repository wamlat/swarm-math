import Subthree.PredictionKernels

/-! One small partition gives mean-square approximation of both count kernels by linear combinations of observed binary counts minus their predictions. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}


theorem ThreePieces.predict (h : R.ThreePieces E F Z)
    (P : Frob.Partition R.Row R.pwr) {ε : ℝ} (he : 0 < ε) :
    ∃ T : Frob.Partition R.Row R.pwr, T.Finer P ∧
      ∀ j : Bool, ∃ K ∈ Submodule.span ℝ (Padded.kernels R.rowWeights R.slotIndex T),
        ∀ᶠ i in U, (R.rowWeights i).avg (fun w v =>
          (R.kernel (R.part E j) i w v - K i w v)^2) < ε := by
  obtain ⟨T,hT,hu⟩ := h.1.predictions P (Real.sqrt_pos.mpr he)
  refine ⟨T,hT,fun j => ?_⟩
  obtain ⟨y,hy,hd⟩ := hu j
  obtain ⟨K,hK,a,rfl,ha⟩ := Quad.represent_span Padded.kernel_lift hy
  refine ⟨K,hK,?_⟩
  have hh := image_dist (R.part E j).rep a
  filter_upwards [ha,hh.eventually (gt_mem_nhds hd)] with i hi gi
  have ht := (pow_lt_pow_left₀ gi dist_nonneg (by decide : 2 ≠ 0)).trans_eq (Real.sq_sqrt he.le)
  rw [hi,dist_eq_norm_sub,← R.kernel_encode (R.part E j) i,← encode_sub,encode_norm] at ht
  rw [Weights.avg_rows]
  exact ht

end Subthree.Run
