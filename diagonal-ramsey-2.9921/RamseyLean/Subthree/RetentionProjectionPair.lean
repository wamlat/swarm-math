import Subthree.RetentionProjectionError

/-! Testing the common row projection against a square kernel gives an exact average of normalized cell pairings. -/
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

lemma piece_pairing (f : W → W → ℝ) (a : A) :
    ⟪encode μ μ f,D.piece s a⟫ = D.law.mass a *
      ⟪encode (D.part a) (D.part a) f,(s a).E 0⟫ := by
  have he : ⟪D.selector a * encode μ μ f * D.selector a,D.piece s a⟫ =
      ⟪encode μ μ f,D.piece s a⟫ := by
    rw [move_right,(D.select_proj a).symm,D.cut_piece,move_left,
      (D.select_proj a).symm,D.piece_cut]
  rw [← he,select_both,real_inner_smul_left]
  rcases (D.law.nonneg a).eq_or_lt with h|h
  · rw [← h,zero_mul,zero_mul]
  rw [piece,ite_eq_left h]

theorem projection_pairing (f : W → W → ℝ) :
    ⟪encode μ μ f,D.projection s⟫ =
      D.law.mean fun a => ⟪encode (D.part a) (D.part a) f,(s a).E 0⟫ := by
  simp only [projection,inner_sum,Weights.mean,piece_pairing]

theorem projection_terms (ν : Weights V) (y : A → V → Vec I) :
    D.projection s * encode μ ν (fun w v => ⟪x (D.tag w) w,y (D.tag w) v⟫) =
      encode μ ν (fun w v => ⟪x (D.tag w) w,y (D.tag w) v⟫) :=
  D.projection_fixes s ν (fun a w v => ⟪x a w,y a v⟫)
    fun a => ⟨_,encode_pair _ _ (x a) (y a)⟩


end Split

end Subthree.Frob.Residual.Retain
