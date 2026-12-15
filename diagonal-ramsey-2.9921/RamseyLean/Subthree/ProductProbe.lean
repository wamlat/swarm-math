import Subthree.KeepFactors

/-! An operator bound on a single split controls every product test across that split. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

variable {E H : Type} {G : Matrix J K ℝ}

variable [Fintype A] [DecidableEq A]

lemma probe {p : A → Prop} [DecidablePred p] {v z : Vec (A → I)}
    (hz : Factors p z) (hv : Op (flat (splitBy p I) v) c) :
    |⟪v,z⟫| ≤ c * ‖z‖ := by
  obtain ⟨u,w,rfl⟩ := as_product hz
  rw [box_test,box_norm,← Real.norm_eq_abs]
  exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_right (hv w)
    (norm_nonneg _)).trans_eq (by ring))

omit [DecidableEq A] [Fintype I] [Fintype A] in
lemma one_factor [Fintype D₀] [DecidableEq D₀]
    (e : Bool × D₀ ≃ A) (j : D₀) (z : D₀ → Vec (Bool → I)) :
    Factors (fun a => (e.symm a).2 = j) (blocks e z) := by
  rw [blocks_split e j]
  apply box_factors
  · intro a
    simp [isolate_left]
  rintro ⟨a,d⟩
  simpa only [isolate_right,Equiv.symm_apply_apply] using d.property

omit [DecidableEq A] [Fintype A] in
lemma inside_support (k : B ⊕ C₀ ≃ A) (e : Bool × D₀ ≃ A) {j : D₀}
    (he : ∀ t, inside k e j t) (i : C₀) : (e.symm (k (.inr i))).2 ≠ j := by
  intro h
  obtain ⟨b,hb⟩ := he (e.symm (k (.inr i))).1
  rw [← h,Prod.mk.eta,Equiv.apply_symm_apply] at hb
  exact Sum.inl_ne_inr (k.injective hb)

end Retain

end Residual

end Subthree.Frob
