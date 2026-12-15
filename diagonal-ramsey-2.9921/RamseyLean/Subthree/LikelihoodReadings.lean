import Subthree.LikelihoodGaussianAxes

/-! The full sequence of Gaussian measurements has exponential moments at a rate depending only on the chosen coordinate and the norm bound. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
open Ent (HasMean)
open Ent.Normal (turn turn_law turn_meas stretch slide surplus gain)
variable {I J K Ω : Type} [Fintype I] [Fintype J] [Fintype K] [MeasurableSpace Ω]
  {μ : Measure Ω} {x r d : ℝ} {a : I → ℝ}
variable {f₁ f₂ : Ω → ℝ} {M N : ℝ}
variable [DecidableEq I] {b : Vec J} {T : Matrix I I ℝ}

def reading (b : Vec J) (T : Matrix I I ℝ) (w : I ⊕ J → ℝ) : ℕ → ℝ
  | 0 => ⟪Tensor.vec (fun j => w (.inr j)),b⟫
  | k+1 => centerForm (T^(k+1)) (fun i => w (.inl i))

def readSize (L : ℝ) : ℕ → ℝ
  | 0 => L
  | k+1 => L^(k+1)

lemma size_nn (hL : 0 ≤ L) (d : ℕ) : 0 ≤ readSize L d := by
  cases d
  · exact hL
  exact pow_nonneg hL _

lemma reading_exp (hL : 0 ≤ L) (hb : ‖b‖ ≤ L) (ht : ‖T‖ ≤ L) (hs : Tᵀ = T) (d : ℕ) :
    Upper (stdLaw (I ⊕ J))
      (fun w => exp (rate (readSize L d) * |reading b T w d|)) (2*envelope (readSize L d)) := by
  cases d with
  | zero =>
    have hx : ∑ j, b j ()^2 ≤ L^2 := by
      rw [← squares]
      exact pow_le_pow_left₀ (norm_nonneg _) hb 2
    simp only [reading,real_inner_comm b,entries]
    exact (linear_exp (a := fun j => b j ()) hL hx).via (ν := stdLaw (I ⊕ J)) (T := fun (w : I ⊕ J → ℝ) j => w (.inr j))
      (by fun_prop) (coordinates_law (e := (Sum.inr : J → I ⊕ J)) Sum.inr_injective)
  | succ k =>
    have h := (frobenius_power T k).trans (pow_le_pow_left₀ (norm_nonneg _) ht _)
    have he : (T^(k+1))ᵀ = T^(k+1) := by rw [Matrix.transpose_pow,hs]
    exact (center_exp (pow_nonneg hL _) he h).via (ν := stdLaw (I ⊕ J)) (T := fun (w : I ⊕ J → ℝ) i => w (.inl i))
      (by fun_prop) (coordinates_law (e := (Sum.inl : I → I ⊕ J)) Sum.inl_injective)

end Chaos

end Subthree.Frob.Residual.Retain
