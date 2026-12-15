import Subthree.FlatScale

/-! A truncated projection keeps the inner product of each surviving pair against either unprojected argument. -/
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

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

variable [DecidableEq I] {P Q : Matrix I I ℝ}

structure Truncated (P : Matrix I I ℝ) (x y : W → Vec I) (B : ℝ) : Prop where
  size : ∀ i, ‖y i‖ ≤ B
  range : ∀ i, P*y i = y i
  pair : ∀ i j, ⟪y i,y j⟫ = 0 ∨ ⟪y i,y j⟫ = ⟪y i,x j⟫

def truncate (x : W → Vec I) (Q : Matrix I I ℝ) (B : ℝ) (i : W) : Vec I :=
  if ‖Q*x i‖ ≤ B then Q*x i else 0

omit [Fintype W] [DecidableEq I] in
lemma truncation (hp : P*Q = Q) (hq : IsProj Q) (hb : 0 ≤ B) (x : W → Vec I) :
    Truncated P x (truncate x Q B) B := by
  constructor
  · intro i
    unfold truncate
    split
    · assumption
    rw [norm_zero]
    exact hb
  · intro i
    unfold truncate
    split
    · rw [← Matrix.mul_assoc,hp]
    rw [Matrix.mul_zero]
  intro i j
  unfold truncate
  split
  · split
    · right
      rw [move_left,← Matrix.mul_assoc,hq.symm,hq.square,move_left,hq.symm]
    exact Or.inl (inner_zero_right _)
  exact Or.inl (inner_zero_left _)

omit [Fintype W] [DecidableEq I] in
lemma Truncated.cap {y : W → Vec I} (h : Truncated P x y B) (i j : W) :
    |⟪y i,y j⟫| ≤ B^2 := by
  rw [sq]
  have he := mul_le_mul (h.size i) (h.size j) (norm_nonneg _) ((norm_nonneg _).trans (h.size i))
  apply (abs_le.mpr ⟨?_,inner_le _ _⟩).trans he
  simpa only [inner_neg_left,norm_neg,neg_le] using inner_le (-y i) (y j)

end Flat

end Residual

end Subthree.Frob
