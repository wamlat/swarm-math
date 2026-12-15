import Subthree.RootedCellRestriction

/-! One side of a labelled array, closed under arbitrary selections and repetitions of slots. -/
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

structure Side (μ : ∀ i, Weights (W i)) (I : ℕ → Type) [∀ i, Fintype (I i)] (A : Type) where
  X : ∀ i, W i → A → Vec (I i)
  moments : ∀ a, HasMoments μ (component X a)

variable (X : Side μ I A)

def Side.take (f : B → A) : Side μ I B where
  X i w b := X.X i w (f b)
  moments b := X.moments (f b)

lemma Side.full : HasMoments μ (tensors X.X) := by
  cases isEmpty_or_nonempty A with
  | inr ha => exact mixed_bounded X.moments
  | inl ha =>
    intro s
    have he (i : ℕ) (w v : W i) : kernel (tensors X.X i) w v = 1 := by
      simp [kernel,tensors,word_inner]
    apply of_limit (x := 1)
    simp only [gramMoment,he,one_pow,Weights.avg_const]
    exact tendsto_const_nhds

def Side.mass (T : Event W) := Cells.total X.full T

def Side.value (P : Level W) (a : P.Label) := P.value X.full a

def Side.core (P : Level W) (a : P.Label) := prim A I (X.value P a)

lemma Side.weighted (T : Event W) (P : Level W) (a : P.Label) (ha : P.event a = T) :
    (P.law μ).mass a • X.value P a = X.mass T := by
  subst T
  exact recover X.full _

end Subthree.Frob.Tensor.Rooted
