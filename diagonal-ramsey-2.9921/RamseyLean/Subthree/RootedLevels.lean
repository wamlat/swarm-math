import Subthree.RootedCovariance

/-! The directed system of all finite observations and its bounded energy. -/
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

scoped instance order (W : ℕ → Type) : Preorder (Level W) where
  le P Q := Q.Finer P
  le_refl := Level.refl
  le_trans _ _ _ h g := Level.Finer.trans g h

scoped instance directed (W : ℕ → Type) : IsDirectedOrder (Level W) :=
  ⟨fun P Q => ⟨P.join Q,P.left Q,P.right Q⟩⟩

scoped instance inhabitedLevels (W : ℕ → Type) : Nonempty (Level W) :=
  ⟨{Label := Unit, tag := fun _ _ => ()}⟩

variable (h : HasMoments μ x)

lemma energy_bounded : BddAbove (Set.range (energy h)) := by
  refine ⟨‖image (covariance h)‖^2,?_⟩
  rintro _ ⟨P,rfl⟩
  exact energy_bound h P

def deficit (P : Level W) := (⨆ Q, energy h Q) - energy h P

lemma deficit_zero : Tendsto (deficit h) atTop (𝓝 0) := by
  have hh : Monotone (energy h) := fun _ _ hp => monotone h hp
  have ht := (tendsto_atTop_ciSup hh (energy_bounded h)).const_sub (⨆ Q, energy h Q)
  rw [sub_self] at ht
  exact ht

lemma gain_le (Q P : Level W) : energy h Q - energy h P ≤ deficit h P :=
  sub_le_sub (le_ciSup (energy_bounded h) Q) le_rfl

end Subthree.Frob.Tensor.Rooted
