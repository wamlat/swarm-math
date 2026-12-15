import Subthree.RootedDisplacement

/-! The two same-side energy increments bound the change of a mixed prediction. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells

variable (e : ∀ i, I i × J i ≃ K i) (h : HasMoments μ x) (g : HasMoments μ y)
  {P Q : Level W} {t : Q.Label → P.Label}

lemma gain (ht : ∀ i w, t (Q.tag i w) = P.tag i w) :
    ‖self (Q.law μ) (change h t)‖^2 ≤ energy h Q - energy h P := by
  have he : prediction (squareMap I) h h Q =
      self (Q.law μ) (change h t) + prediction (squareMap I) h h P :=
    sub_eq_iff_eq_add.mp (displacement _ h h ht)
  have hn : 0 ≤ ⟪self (Q.law μ) (change h t),prediction (squareMap I) h h P⟫ :=
    self_positive _ _ _ _
  rw [energy,energy,he,norm_add_sq_real]
  linarith only [hn]

lemma monotone (hp : Q.Finer P) : energy h P ≤ energy h Q := by
  obtain ⟨_,ht⟩ := hp
  exact sub_nonneg.mp ((sq_nonneg _).trans (gain h ht))

theorem gain_mixed (hp : Q.Finer P) :
    ‖prediction e h g Q - prediction e h g P‖^2 ≤
      energy h Q - energy h P + (energy g Q - energy g P) := by
  obtain ⟨t,ht⟩ := hp
  rw [displacement e h g ht]
  exact (joint_bound e _ _ _).trans (add_le_add (gain h ht) (gain g ht))

end Subthree.Frob.Tensor.Rooted
