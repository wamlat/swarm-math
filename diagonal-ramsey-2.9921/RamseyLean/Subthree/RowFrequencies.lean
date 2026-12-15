import Subthree.RunWindow

/-! Row eigenvalues fix a single indexing for all cumulative spectral sums, including ties. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

def axesOf (μ : Weights W) (x : W → Vec I) :=
  (ofSet μ x Set.univ).basis

def frequency (μ : Weights W) (x : W → Vec I) := (axesOf μ x).d

lemma frequency_nonneg (μ : Weights W) (x : W → Vec I) (i : W) : 0 ≤ frequency μ x i :=
  (axesOf μ x).dn i

lemma frequency_total (μ : Weights W) (x : W → Vec I) :
    ∑ i, frequency μ x i ^ 2 = gramMoment μ x 4 := by
  rw [← sqGram_norm,(ofSet μ x Set.univ).sqGram_eq,Axes.norm_sq]
  rfl

lemma frequency_eq (μ : Weights W) (x : W → Vec I) :
    sqGram μ x = (axesOf μ x).p.mat (frequency μ x) :=
  (ofSet μ x Set.univ).sqGram_eq

lemma frequency_mass (S : Set ℝ) [DecidablePred (· ∈ S)] :
    (ofSet μ x S).mass = ∑ i with frequency μ x i ∈ S, frequency μ x i ^ 2 := by
  classical
  rw [← norm_mass,row_eq,Axes.norm_sq,sum_filter]
  apply sum_congr rfl
  intro i _
  change ((ofSet μ x S).keep (frequency μ x i) * frequency μ x i)^2 = _
  by_cases h : frequency μ x i ∈ S <;> simp [ofSet,h]

lemma slice_mass (μ : Weights W) (x : W → Vec I) (n t δ : ℝ) :
    (slice μ x n t δ).mass =
      ∑ i with t^2 ≤ n*frequency μ x i ∧ frequency μ x i ≤ δ, frequency μ x i ^ 2 := by
  classical
  unfold slice
  rw [frequency_mass]
  congr 1

end Band

end Residual

end Subthree.Frob
