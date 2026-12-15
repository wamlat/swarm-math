import Subthree.PivotFourth

/-! Vanishing in the matrix tests of Section 26 along the graph filter. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Pivot
open Retain
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {x z : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
  {X Y : ∀ i, Matrix (I i) (J i) ℝ} {Z : ∀ i, Matrix (J i) (K i) ℝ}
  {B C M ε δ a b : ℝ}

def Invisible (n : ℕ → ℕ) (X : ∀ i, Matrix (I i) (J i) ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, Top (X i) ((n i : ℝ)^2) ε

def SmallOp (X : ∀ i, Matrix (I i) (J i) ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in U, Op (X i) ε

lemma Invisible.mono {f : ℕ → ℝ} (hf : Tendsto f U (𝓝 0))
    (ht : ∀ᶠ i in U, Top (X i) ((n i:ℝ)^2) (f i)) : Invisible n X := by
  intro ε he
  filter_upwards [ht,hf.eventually (gt_mem_nhds he)] with i hi hs
  intro _ _ D hd hn
  exact (hi D hd hn).trans hs.le

lemma Invisible.of_norm (n : ℕ → ℕ) (ht : Tendsto (fun i => ‖X i‖) U (𝓝 0)) :
    Invisible n X := by
  have hf := ht.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hf
  apply Invisible.mono hf
  filter_upwards with i
  exact Top.of_norm le_rfl _

lemma Invisible.transpose (h : Invisible n X) : Invisible n (fun i => (X i)ᵀ) := by
  intro ε he
  filter_upwards [h ε he] with i hi
  exact Top.transpose hi

lemma Invisible.add (h : Invisible n X) (g : Invisible n Y) :
    Invisible n (fun i => X i + Y i) := by
  intro ε he
  have hp : 0 < ε/4 := by positivity
  filter_upwards [h _ hp,g _ hp] with i hi hi'
  intro _ _ D hd hn
  exact (Top.add hi hi' D hd hn).trans_eq (by ring)

lemma Invisible.sub (h : Invisible n X) (g : Invisible n Y) :
    Invisible n (fun i => X i - Y i) := by
  intro ε he
  have hp : 0 < ε/4 := by positivity
  filter_upwards [h _ hp,g _ hp] with i hi hi'
  intro _ _ D hd hn
  exact (Top.sub hi hi' D hd hn).trans_eq (by ring)

lemma Invisible.small_op (hn : Tendsto n U atTop) (h : Invisible n X) : SmallOp X := by
  intro ε he
  filter_upwards [h (ε^2) (by positivity),hn.eventually (eventually_ge_atTop 1)] with i hi hs
  have hs' : 1 ≤ (n i:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hs)
  intro _ _ D
  simpa only [Real.sqrt_sq he.le] using Top.op hi hs' (sq_nonneg _) D


end Pivot

end Residual

end Subthree.Frob
