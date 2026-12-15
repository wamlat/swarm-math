import Subthree.RunRectangles

/-! The third part gives zero against every admissible list count and every subgaussian square test. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}


namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h

theorem counts (j : Bool) {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
    {A B : Lists R.Row I R.pwr} (ha : A.μ = R.rowWeights) (hb : B.μ = R.rowWeights) :
    Tendsto (fun i => (R.rowWeights i).avg (fun x y =>
      Labels.matchesAt (A.f i) (B.f i) x y * R.kernel (R.part Z j) i x y))
        U (𝓝 0) := by
  obtain ⟨X,hx,Y,hy,he⟩ := Padded.all_counts (Padded.cubic R.pwr_limit) ha hb
  have hz := (h.2 j).rest_first R.list_quad_orthogonal (Generator.pair_mem hx hy)
  change ⟪project _ _,(R.part Z j).elem⟫ = _ at hz
  rw [project_inner,project_ops (R.part Z j).bounded,he] at hz
  have ht := image_inner (A.counts B) (R.part Z j).rep
  rw [← RowOp.elem,hz] at ht
  apply ht.congr'
  filter_upwards with i
  rw [Lists.count_value,ha,hb,← R.kernel_encode (R.part Z j) i,encode_inner,Weights.avg_rows]

theorem squares (j : Bool) {x y : ∀ i, R.Row i → Tensor.Vec (R.quadIndex i)}
    (hx : Quad.Family R.rowWeights R.pwr x) (hy : Quad.Family R.rowWeights R.pwr y) :
    Tendsto (fun i => (R.rowWeights i).avg (fun w v =>
      ⟪x i w,y i v⟫^2 * R.kernel (R.part Z j) i w v)) U (𝓝 0) := by
  obtain ⟨X,hX,h₁⟩ := hx.realize
  obtain ⟨Y,hY,h₂⟩ := hy.realize
  have hz := (h.2 j).rest_second R.list_quad_orthogonal (Generator.pair_mem hX hY)
  change ⟪project _ _,(R.part Z j).elem⟫ = _ at hz
  rw [project_inner,project_ops (R.part Z j).bounded] at hz
  have ht := image_inner (X.pair Y) (R.part Z j).rep
  rw [← RowOp.elem,hz] at ht
  apply ht.congr'
  filter_upwards with i
  change ⟪X.T i * _root_.Matrix.transpose (Y.T i),(R.part Z j).rep.val i⟫ = _
  rw [h₁,h₂,Quad.matrix,Quad.matrix,Quad.feature_kernel,← R.kernel_encode (R.part Z j) i,
    encode_inner,Weights.avg_rows]
  simp only [pow_two]

end ThreePieces

end Subthree.Run
