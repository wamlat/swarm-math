import Subthree.AllListCounts

/-! The list test and cross-rectangle bounds in the finite graph
laws, with convergence along the chosen ultrafilter. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

namespace CountPiece
variable {E : Projector R.Row} (h : R.CountPiece E)
include h

theorem count_average (j : Bool) {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {A B : Lists R.Row I R.pwr} (ha : A.μ = R.rowWeights) (hb : B.μ = R.rowWeights) :
    Tendsto (fun i => (R.rowWeights i).avg (fun x y =>
      Labels.matchesAt (A.f i) (B.f i) x y * R.kernel (R.part E.complement j) i x y))
        U (𝓝 0) := by
  obtain ⟨X,hx,Y,hy,he⟩ := Padded.all_counts (Padded.cubic R.pwr_limit) ha hb
  have ht := image_inner (A.counts B) (R.part E.complement j).rep
  rw [← he,← RowOp.elem,h.complement_test j hx hy] at ht
  apply ht.congr'
  filter_upwards with i
  rw [Lists.count_value,ha,hb,← R.kernel_encode (R.part E.complement j) i,encode_inner,
    Weights.avg_rows]

theorem cross_average (j k : Bool) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ s t : Finset (R.Row i),
      |∑ x ∈ s, ∑ y ∈ t, (R.rowWeights i).mass x * (R.rowWeights i).mass y *
        (R.kernel (R.part E j) i x y * R.kernel (R.part E.complement k) i x y)| ≤ ε := by
  filter_upwards [h.rectangles j k ε he] with i hi s t
  apply le_trans _ (hi s t)
  apply le_of_eq
  congr 1
  rw [← R.kernel_encode (R.part E j) i,← R.kernel_encode (R.part E.complement k) i]
  unfold boxPair
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [encode,Matrix.of_apply]
  rw [mul_mul_mul_comm (√_ * √_),← sq,mul_pow,
    Real.sq_sqrt ((R.rowWeights i).nonneg _),Real.sq_sqrt ((R.rowWeights i).nonneg _)]

end CountPiece
end Subthree.Run
