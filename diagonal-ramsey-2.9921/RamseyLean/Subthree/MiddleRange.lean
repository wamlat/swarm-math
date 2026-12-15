import Subthree.LowerUniform

/-! After excluding both ends a fixed positive fraction of the regression trace lies in the middle. -/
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

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

variable {T₀ : Matrix (J × K) I ℝ}

variable {κ ζ : ℝ}

variable [DecidableEq I] [DecidableEq J] {N₀ : ℝ}
variable {f : Fitted μ x J l r D B ε H K₁ ξ}

omit [DecidableEq W] in
lemma split_mass {A : Matrix J I ℝ} (s : Spectrum A 1) (a b : ℝ) :
    ‖A‖^2 ≤ sliceMass s (Set.Iic a) + sliceMass s (Set.Ioc a b) + upperMass s b := by
  have he := s.col
  rw [one_smul] at he
  rw [← gram_columns,← he,s.q.trace,sliceMass,sliceMass,upperMass,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  simp only [selectBit,Set.mem_Iic,Set.mem_Ioc]
  have hn := s.en i
  split_ifs <;> simp_all only [one_mul,zero_mul,add_zero,zero_add] <;> grind

def Fitted.Middle (f : Fitted μ x J n r D B ε H K₁ ξ) (κ δ : ℝ) :=
  ∀ s : ∀ j, Spectrum (f.matrix j) 1,
    n^2*(ξ/2) < ∑ j, sliceMass (s j) (Set.Ioc (κ/n) δ)

omit [DecidableEq W] in
theorem middle_range (f : Fitted μ x J n r D B ε H K₁ ξ) (hu : f.Upper δ (ξ/4))
    (hl : f.Lower κ (ξ/4)) : f.Middle κ δ := by
  intro s
  have he := f.total.trans_le (sum_le_sum fun j _ => split_mass (s j) (κ/n) δ)
  rw [sum_add_distrib,sum_add_distrib] at he
  linarith only [he,hu s,hl s]


end Localize

end Residual

end Subthree.Frob
