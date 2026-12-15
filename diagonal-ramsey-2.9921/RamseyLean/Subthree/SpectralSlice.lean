import Subthree.LowParameters

/-! Right spectral projections on arbitrary sets of squared singular values. -/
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

variable [DecidableEq I] [DecidableEq J] {A₀ : Matrix J I ℝ}
  (s₁ : Spectrum A₀ 1) {S₁ : Set ℝ}
open scoped Classical

def selectBit (S : Set ℝ) (a : ℝ) := if a ∈ S then (1:ℝ) else 0

def sliceProj (S : Set ℝ) := s₁.q.mat fun i => selectBit S (s₁.e i)

def sliceMass (S : Set ℝ) := ∑ i, selectBit S (s₁.e i) * s₁.e i

lemma bit_square (S : Set ℝ) (t : ℝ) : selectBit S t ^ 2 = selectBit S t := by
  unfold selectBit
  split <;> simp

lemma slice_projection (S : Set ℝ) : IsProj (sliceProj s₁ S) := by
  unfold sliceProj
  refine ⟨s₁.q.symm _,?_⟩
  rw [← s₁.q.mul]
  exact congrArg s₁.q.mat (funext fun i => by rw [← sq,bit_square])

lemma slice_gram (S : Set ℝ) :
    (A₀*sliceProj s₁ S)ᵀ*(A₀*sliceProj s₁ S) =
      s₁.q.mat (fun i => selectBit S (s₁.e i) * s₁.e i) := by
  simpa only [sliceProj,one_smul,bit_square] using
    s₁.col_sandwich (fun i => selectBit S (s₁.e i))

lemma slice_mass (S : Set ℝ) : ‖A₀*sliceProj s₁ S‖^2 = sliceMass s₁ S := by
  rw [← gram_columns,slice_gram,s₁.q.trace,sliceMass]

lemma slice_pair (S : Set ℝ) :
    ⟪A₀*sliceProj s₁ S,A₀⟫ = ‖A₀*sliceProj s₁ S‖^2 := by
  have hp := slice_projection s₁ S
  rw [← real_inner_self_eq_norm_sq,move_right,move_right,hp.symm,Matrix.mul_assoc,hp.square]


end Localize

end Residual

end Subthree.Frob
