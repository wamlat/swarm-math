import Subthree.StackedBounds

/-! The right test budget bounds the energy of the grouped row, and contraction preserves the full sequence of moment bounds. -/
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

namespace Grouping
open Slots Coupling
open scoped Classical
variable {A B C₀ D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C₀] [DecidableEq C₀] [Fintype D] [DecidableEq D]
  {f : W → ℝ} {F G : ℕ → ℝ} {H M d r₀ ε δ : ℝ}

open Padded (slot slot_norm slot_bound)
open Localize (padRows pad_read pad_energy pad_envelope)
variable {E H₀ : Type} [Fintype E] [DecidableEq E] [Fintype H₀] [DecidableEq H₀]
  {g : B ⊕ C₀ ≃ A} {z : Vec (A → I)}

open Retain (copiesOf)

def powerCost (C : Type) [Fintype C] (F : ℕ → ℝ) (p : ℕ) := F (Fintype.card C * p)

lemma copies_moments (C : Type) [Fintype C] [DecidableEq C] (hx : Envelope μ x F) :
    Envelope μ (copiesOf C x) (powerCost C F) := by
  intro p
  simp only [gramMoment,kernel,copiesOf,word_power,← pow_mul]
  exact hx _

def compressed (x : W → Vec I) (T : Matrix (C₀ → I) J ℝ) (f : W → ℝ) (w : W) :=
  f w • (Tᵀ * copiesOf C₀ x w)

variable {T : Matrix (C₀ → I) J ℝ}

lemma compressed_bound (h : Op T 1) (hf : ∀ i, |f i| ≤ M) (hx : Envelope μ x F) :
    Envelope μ (compressed x T f) (weightedCost (powerCost C₀ F) M) :=
  weight_moment ((copies_moments C₀ hx).map (Op.transpose h zero_le_one)) hf

lemma compressed_size (h : Op T 1) (hf : ∀ i, |f i| ≤ M) (hx : Envelope μ x F)
    (ht : ‖T‖ ≤ H*n) :
    energy μ (compressed x T f) ≤ M^2*((powerCost C₀ F 2+1)*H)*n := by
  apply weight_size _ hf
  have hu := copies_moments C₀ hx
  apply (Trim.gram_cost Tᵀ hu).trans
  rw [Matrix.transpose_transpose,gram_norm,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (add_nonneg (hu.nonneg 2) zero_le_one)
  exact (Op.transpose h zero_le_one T).trans (by rwa [one_mul])

end Grouping

end Residual

end Subthree.Frob
