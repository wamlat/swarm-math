import Subthree.ZeroEvaluation

/-! Evaluating a product of two blocks gives a product of evaluations.
If either factor vanishes in mean square, every bounded test vanishes. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Tensor

variable {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C]

open Overlaps
variable {W : ℕ → Type} [∀ i, Fintype (W i)]
  (μ : ∀ i, Weights (W i)) (T : ∀ i, W i → Vec (I i))

variable {μ T} (h : HasMoments μ T)

variable (e : B ⊕ C ≃ A) (x : Seq (Slots B I)) (y : Seq (Slots C I))

omit [∀ i, Fintype (W i)] in
lemma split_value (T : ∀ i, W i → Vec (I i)) (i : ℕ) (w : W i) :
    ⟪(combine e x y).val i,rowPower A T i w⟫ =
    ⟪x.val i,rowPower B T i w⟫ * ⟪y.val i,rowPower C T i w⟫ := by
  change ⟪box (glue e (I i)) (x.val i) (y.val i),word (same A T i w)⟫ = _
  rw [word_split e,box_inner]
  rfl

lemma split_test (f : Mask W) :
    Tendsto (fun i => (μ i).mean fun w => f.f i w *
      (⟪x.val i,rowPower B T i w⟫ * ⟪y.val i,rowPower C T i w⟫)) U
      (𝓝 ⟪image (combine e x y),image (mass A h f)⟫) := by
  apply ((h.rows A).test (combine e x y) f).congr'
  filter_upwards with i
  simp only [split_value]

lemma split_zero (f : Mask W)
    (hz : second μ (rowPower B T) x = 0 ∨ second μ (rowPower C T) y = 0) :
    ⟪image (combine e x y),image (mass A h f)⟫ = 0 := by
  obtain ⟨M,hM⟩ := f.bound
  have hu := le_of_tendsto_of_tendsto ((split_test h e x y f).pow 2)
    ((((h.rows B).second_limit x).const_mul (M^2)).mul ((h.rows C).second_limit y))
    (hM.mono fun i hi => masked_cs (μ i) (fun w => ⟪x.val i,rowPower B T i w⟫)
      (fun w => ⟪y.val i,rowPower C T i w⟫) (f.f i) hi)
  rcases hz with hz|hz
  · rw [hz,mul_zero,zero_mul] at hu
    exact sq_zero hu
  rw [hz,mul_zero] at hu
  exact sq_zero hu

end Tensor
end Subthree.Frob
