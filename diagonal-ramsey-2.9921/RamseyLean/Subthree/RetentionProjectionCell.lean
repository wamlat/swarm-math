import Subthree.RetentionCellRestriction

/-! Restrict the polar projection to a single cell, setting it to zero on labels with zero mass. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
namespace Split
variable [DecidableEq W] (D : Split μ A) {a c : A}
variable [DecidableEq I] {x : A → W → Vec I}
  (s : ∀ a, Spectrum (analysis (D.part a) (x a)) 1)

omit [DecidableEq I] [Fintype I] in
lemma selector_support (h : 0 < D.law.mass a) (v : W → Vec I) :
    D.selector a * analysis (D.part a) v = analysis (D.part a) v := by
  ext w i
  rw [select_row]
  by_cases ht : D.tag w = a
  · rw [Sampling.hit_one ht,one_mul]
  have he : (D.part a).mass w = 0 := by
    have hu := D.mass_identity a w
    rw [Sampling.hit_zero ht,mul_zero] at hu
    exact (mul_eq_zero.mp hu.symm).resolve_left h.ne'
  simp [analysis,Frob.rows,he]

def piece (a : A) := if 0 < D.law.mass a then (s a).E 0 else 0

lemma piece_proj (a : A) : IsProj (D.piece s a) := by
  rw [piece]
  split
  · exact (s a).isProj _
  exact ⟨Matrix.transpose_zero,Matrix.zero_mul _⟩

lemma piece_cut (a : A) : D.selector a * D.piece s a = D.piece s a := by
  rw [piece]
  split
  · next ha =>
    rw [← unit_left,← Matrix.mul_assoc,unitPart,← Matrix.mul_assoc,
      D.selector_support ha]
  rw [Matrix.mul_zero]

lemma cut_piece (a : A) : D.piece s a * D.selector a = D.piece s a := by
  simpa only [Matrix.transpose_mul,(D.piece_proj s a).symm,(D.select_proj a).symm]
    using congrArg Matrix.transpose (D.piece_cut s a)


end Split

end Subthree.Frob.Residual.Retain
