import Subthree.BulkCut

/-! A test of Hilbert–Schmidt radius squared n controls the projected energy and the whole discarded tail. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

open Residual.Retain Residual.Localize
variable {A : Matrix W I ℝ} {B : Matrix I V ℝ} {P : Matrix I I ℝ}

lemma cut_top [DecidableEq I] (ht : Top B n b) (hn : 0 < n) (hk : 0 < K)
    (ha : ‖A‖^2 ≤ K) :
    ∃ P : Matrix I I ℝ, IsProj P ∧ ‖P*B‖^2 ≤ b ∧
      n*‖A*(1-P)*B‖^2 ≤ K*b := by
  have h := div_pos hk hn
  obtain ⟨P,hp,hq,ho⟩ := Bulk.cut A h
  have he := div_mul_cancel₀ K hn.ne'
  have hh : ‖P‖^2 ≤ n := le_of_mul_le_mul_left ((hq.trans ha).trans_eq he.symm) h
  refine ⟨P,hp,ht P hp.bound hh,?_⟩
  have hl : ‖A*(1-P)‖^2 ≤ (√(K/n))^2*n := by
    rw [Real.sq_sqrt h.le,he]
    exact (pow_le_pow_left₀ (norm_nonneg _)
      ((Op.right hp.compl.bound zero_le_one A).trans_eq (one_mul _)) 2).trans ha
  have hv := ht.test (Real.sqrt_pos.mpr h) ho hl
  rw [Real.sq_sqrt h.le] at hv
  exact (mul_le_mul_of_nonneg_left hv hn.le).trans_eq
    (by rw [← mul_assoc,mul_div_cancel₀ _ hn.ne'])

lemma proj_energy (σ : Weights W) (ν : Weights V) (u : W → Vec I) (q : V → Vec I) :
    Mixed.err σ ν (proj u q) = ‖analysis σ u * (analysis ν q)ᵀ‖^2 := by
  classical
  have h := analysis_inner σ ν u q (1 : Matrix I I ℝ)
  simp only [Matrix.mul_one,Matrix.one_mul] at h
  unfold proj
  rw [← encode_norm,h]

lemma proj_tail [DecidableEq I] (σ : Weights W) (ν : Weights V)
    (u : W → Vec I) (q : V → Vec I) (P : Matrix I I ℝ) :
    Mixed.err σ ν (fun i y => proj u q i y - proj u (fun z => P*q z) i y) =
      ‖analysis σ u * (1-P) * (analysis ν q)ᵀ‖^2 := by
  rw [← analysis_inner,encode_norm]
  simp only [Matrix.sub_mul,Matrix.one_mul,inner_sub_right,proj]

lemma proj_norm (ν : Weights V) (q : V → Vec I) (P : Matrix I I ℝ) :
    ν.mean (fun y => ‖P*q y‖^2) = ‖P*(analysis ν q)ᵀ‖^2 := by
  rw [← analysis_norm,analysis_map,← Matrix.frobenius_norm_transpose (analysis ν q * _),
    Matrix.transpose_mul,Matrix.transpose_transpose]


end Bulk

end Subthree
