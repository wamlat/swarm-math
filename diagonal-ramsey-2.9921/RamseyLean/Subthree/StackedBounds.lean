import Subthree.StackedMoment

/-! The original source and the grouped input still obey the row bounds after zero extension. -/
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

lemma pad_source [DecidableEq J] (e : I ↪ J) (hs : Source μ x n c C) :
    Source μ (padRows e x) n c C := by
  refine ⟨hs.rate,by rw [pad_energy]; exact hs.length,?_,hs.cost⟩
  simpa only [momentLog,kernel,Localize.pad_inner] using hs.moment

variable [DecidableEq I] {y : W → Vec (C₀ → I)}

omit [Fintype B] [DecidableEq B] in
lemma stacked_rows (p : B) (hp : Prior μ x n d b a C)
    (hy : Envelope μ y G) (he : energy μ y ≤ M*n) :
    Trim.Rows μ (stacked B x y) (.inl p) n (max d M) a (sourcePrice d C)
      (joinedCost (Weighted.momentBound a C) G) := by
  let e : I ↪ Ground C₀ I := Function.Embedding.inl
  let u : (C₀ → I) ↪ Ground C₀ I := Function.Embedding.inr
  have hs : energy μ (padRows e x) ≤ d*n := by rw [pad_energy]; exact μ.mean_le hp.size
  have ht : energy μ (padRows u y) ≤ M*n := by rwa [pad_energy]
  refine ⟨pad_source e (prior_source hp),?_,?_⟩
  · rintro (i|i)
    · exact (pad_envelope e (prior_envelope hp)).mono fun _ => le_max_left _ _
    exact (pad_envelope u hy).mono fun _ => le_max_right _ _
  rintro (i|i)
  · exact hs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.power.le)
  exact ht.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp.power.le)

end Grouping

end Residual

end Subthree.Frob
