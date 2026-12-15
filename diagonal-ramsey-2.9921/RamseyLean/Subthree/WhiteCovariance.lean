import Subthree.WhiteWeight

/-! The normalized coordinates have a projection as their scaled covariance on either side. -/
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

def whitening (δ : ℝ) := s₀.q.mat fun i => multiplier δ (s₀.e i)

def retained (δ : ℝ) := s₀.q.mat fun i => sharp δ (s₀.e i)

lemma whitening_op (hd : 0 < δ) : Op (whitening s₀ δ) (1/√δ) :=
  s₀.q.operator (by positivity) fun _ => multiplier_size hd _

lemma white_covariance (hd : 0 < δ) :
    Isotropic (Z * whitening s₀ δ) n (retained s₀ δ) := by
  unfold whitening retained
  constructor
  · refine ⟨s₀.q.symm _,?_⟩
    rw [← s₀.q.mul]
    apply congrArg s₀.q.mat
    funext i
    unfold sharp
    split <;> simp
  · rw [s₀.col_sandwich]
    simp only [multiplier_square hd]
  · rw [Matrix.mul_assoc,← s₀.q.mul]
    simp only [multiplier_proj]

lemma white_rows (hd : 0 < δ) :
    n • ((Z * whitening s₀ δ) * (Z * whitening s₀ δ)ᵀ) = s₀.E δ := by
  unfold whitening
  rw [← s₀.commute (multiplier δ),s₀.row_sandwich]
  simp only [Spectrum.E,multiplier_square hd]


end Localize

end Residual

end Subthree.Frob
