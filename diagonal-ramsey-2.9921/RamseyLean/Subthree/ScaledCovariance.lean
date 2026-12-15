import Subthree.WhiteCovariance

/-! Control the eigenvalues and trace of the scaled row covariance. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

variable [DecidableEq W] [DecidableEq I] (s₀ : Spectrum Z n)

omit [DecidableEq W] [DecidableEq I] in
lemma scaled_rows (hn : 0 < n) (hd : 0 < D) (ho : Op Z (√(D/n))) :
    Op (n • (Z*Zᵀ)) D := by
  have hu : Op (n • (Z*Zᵀ)) (|n| * (√(D/n))^2) :=
    Op.smul (op_gram ho (by positivity)) n
  rwa [abs_of_pos hn,Real.sq_sqrt (by positivity),mul_div_cancel₀ _ hn.ne'] at hu

lemma row_entries (hn : 0 < n) (hd : 0 < D) (ho : Op Z (√(D/n))) :
    ∀ i, s₀.d i ≤ D := by
  have he : Op (n • (Z*Zᵀ)) D := scaled_rows hn hd ho
  rw [← s₀.row] at he
  exact fun i => (le_abs_self _).trans (s₀.p.entries hd.le he i)

lemma row_mass (hn : 0 < n) (hl : ‖Z‖^2 ≤ D*n) : ∑ i, s₀.d i ≤ D*n^2 := by
  rw [← s₀.p.trace,s₀.row,Matrix.trace_smul,smul_eq_mul,← inner_trace',real_inner_self_eq_norm_sq]
  exact (mul_le_mul_of_nonneg_left hl hn.le).trans_eq (by ring)


end Localize

end Residual

end Subthree.Frob
