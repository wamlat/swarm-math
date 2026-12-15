import Subthree.RootedApproximationSum

/-! Testing with the sign of the coarse error upgrades rectangle convergence to convergence in mean absolute value. -/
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

def magnitude (μ : ∀ i, Weights (W i)) (H : Table W) (P : Level W) :=
  (P.law μ).avg fun a b => |H P a b|

theorem WeakZero.strong (h : WeakZero μ H) (g : Approximated μ H) :
    Tendsto (magnitude μ H) atTop (𝓝 0) := by
  obtain ⟨r,hr,hg⟩ := g
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr
  · intro P
    rw [magnitude,Weights.avg_rows]
    exact (P.law μ).mean_nonneg fun _ => (P.law μ).mean_nonneg fun _ => abs_nonneg _
  intro P
  let V := fun a b => Observe.signOf (H P a b)
  have hv : ∀ a b, |V a b| ≤ 1 := by
    intro a b
    unfold V Observe.signOf
    split <;> norm_num
  have hs : test μ P V (H P) = magnitude μ H P := by
    simp only [test,V,Observe.sign_abs,magnitude]
  have ht := ((h P V).sub_const (test μ P V (H P))).abs
  rw [zero_sub,abs_neg,hs] at ht
  refine (le_abs_self _).trans (le_of_tendsto ht ?_)
  filter_upwards [eventually_ge_atTop P] with Q hQ
  rw [← hs]
  exact hg hQ V hv

end Subthree.Frob.Tensor.Rooted
