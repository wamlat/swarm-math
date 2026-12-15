import Subthree.RunRecipeComparison

/-! Combine two families of Gram entries in one ambient space without changing any single-entry moment bound. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {P : Level W} {n m : ℕ}
open scoped RealInnerProductSpace Matrix.Norms.Frobenius
variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {I : ℕ → Type} [∀ i, Fintype (I i)] {N : ℕ → ℕ}
open Ent.Normal (pairVec pair_inner)
variable {L : ℕ → Type} [∀ i, Fintype (L i)] {J K : Type}
  {X Z : Side μ I J} {X' Z' : Side μ L K} {b : ℝ}

abbrev plus (I L : ℕ → Type) (i : ℕ) := I i ⊕ L i

def joinVec (X : Side μ I J) (X' : Side μ L K) (i : ℕ) (w : W i) :
    J ⊕ K → Vec (plus I L i) :=
  Sum.elim (fun j => pairVec (X.X i w j) 0) (fun k => pairVec 0 (X'.X i w k))

lemma joined_left (j : J) (i n : ℕ) :
    gramMoment (μ i) (component (joinVec X X') (.inl j) i) n =
      gramMoment (μ i) (component X.X j i) n := by
  simp only [gramMoment,Tensor.kernel,component,joinVec,Sum.elim_inl,pair_inner,
    inner_zero_left,add_zero]

lemma joined_right (k : K) (i n : ℕ) :
    gramMoment (μ i) (component (joinVec X X') (.inr k) i) n =
      gramMoment (μ i) (component X'.X k i) n := by
  simp only [gramMoment,Tensor.kernel,component,joinVec,Sum.elim_inr,pair_inner,
    inner_zero_left,zero_add]

def joinSide (X : Side μ I J) (X' : Side μ L K) : Side μ (plus I L) (J ⊕ K) where
  X := joinVec X X'
  moments := by
    rintro (j|k) s
    · simp_rw [joined_left]; exact X.moments j s
    simp_rw [joined_right]; exact X'.moments k s

theorem join_growth (hx : ∀ j, Growth μ (component X.X j) b)
    (hy : ∀ k, Growth μ (component X'.X k) b) :
    ∀ i, Growth μ (component (joinSide X X').X i) b := by
  rintro (j|k)
  · simpa only [Growth,joinSide,joined_left] using hx j
  simpa only [Growth,joinSide,joined_right] using hy k

end Subthree.Frob.Loeb
