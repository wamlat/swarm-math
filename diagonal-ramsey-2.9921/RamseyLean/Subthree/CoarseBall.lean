import Subthree.CoarseOffsetCost

/-! Project each vector radially to a centered ball. The same factor applies to both coefficient blocks. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable {x : W → Vec K}
open Localize (prodVec productRows kron_product)
variable {ρ σ : Weights W} {B : W → V → ℝ}
open Pivot (column column_analysis)

def shrink (r : ℝ) (x : Vec K) : ℝ := if ‖x‖ ≤ r then 1 else r/‖x‖

lemma shrink_mem (hr : 0 ≤ r) (x : Vec K) : shrink r x ∈ Set.Icc (0:ℝ) 1 := by
  unfold shrink
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have hx := lt_of_not_ge h
    exact ⟨div_nonneg hr (norm_nonneg _),(div_le_one (hr.trans_lt hx)).mpr hx.le⟩

lemma shrink_le (hr : 0 ≤ r) (x : Vec K) : ‖shrink r x • x‖ ≤ r := by
  rw [norm_smul,Real.norm_of_nonneg (shrink_mem hr x).1]
  unfold shrink
  split
  · rwa [one_mul]
  next h =>
    rw [div_mul_cancel₀ _ (hr.trans_lt (lt_of_not_ge h)).ne']

lemma shrink_close (x z : Vec K) (hz : ‖z‖ ≤ r) :
    ‖shrink r x • x - z‖^2 ≤ ‖x-z‖^2 := by
  unfold shrink
  split
  · rw [one_smul]
  next h =>
    have hn := (norm_nonneg _).trans hz
    have hp := hn.trans_lt (lt_of_not_ge h)
    have hl := (div_le_one hp).mpr (lt_of_not_ge h).le
    have hu := (inner_le x z).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))
    rw [norm_sub_sq_real,norm_sub_sq_real,real_inner_smul_left,norm_smul,
      Real.norm_of_nonneg (div_nonneg hn hp.le),div_mul_cancel₀ _ hp.ne']
    have he := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hl)
    have hm : r / ‖x‖ * (‖x‖*r) = r^2 := by rw [← mul_assoc,div_mul_cancel₀ _ hp.ne',sq]
    rw [sub_mul,sub_mul,hm] at he
    nlinarith only [he,sq_nonneg (‖x‖ - r)]

end Subthree.Frob.Residual.Retain
