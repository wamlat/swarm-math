import Subthree.RootedFastTest

/-! One nested schedule for countably many arrays, allowing different lengths and dimensions. -/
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
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}

structure TestArray (μ : ∀ i, Weights (W i)) where
  A : Type
  [fin : Fintype A]
  [eq : DecidableEq A]
  I : ℕ → Type
  [dim : ∀ i, Fintype (I i)]
  X : Side μ I A
  Y : Side μ I A
  a : A

attribute [instance] TestArray.fin TestArray.eq TestArray.dim

def TestArray.ready (T : TestArray μ) (p : ℕ → Level W) := Ready T.X T.Y T.a p

variable {ι κ : Type} [Countable ι] [Countable κ]

theorem universal_sequence (T : ι → TestArray μ) (q : κ → Level W) :
    ∃ p : ℕ → Level W, Monotone p ∧
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧
      ∀ s : ℕ → Level W, (∀ᶠ n in atTop, p n ≤ s n) →
        ∀ j, (T j).ready s := by
  let V := fun t : Σ i, Request (T i).A =>
    requirement (T t.1).X (T t.1).Y (T t.1).a t.2
  obtain ⟨p,hp,hq,hv⟩ := fast_sequence V (fun _ => requirement_zero _ _ _ _) q
  exact ⟨p,hp,hq,fun s hs i => ready_of_fast _ _ _ (fun r => hv s hs ⟨i,r⟩)⟩

end Subthree.Frob.Tensor.Rooted
