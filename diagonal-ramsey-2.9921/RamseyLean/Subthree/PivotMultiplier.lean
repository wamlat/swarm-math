import Subthree.RunPivotSuccess

/-! The finite row multiplier converges to the exponential for varying arguments. -/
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

open Ent Tails
variable {r ξ : ℕ → ℝ} {u : ℝ} {f g : ∀ i, V i → ℝ}

def bump (m : ℕ) (x : ℝ) := (max (1 + x / m) 0)^m

lemma bump_nn (m : ℕ) (x : ℝ) : 0 ≤ bump m x :=
  pow_nonneg (le_max_right _ _) _

lemma bump_limit {t : ℕ → ℝ} (hp : ∀ i, 0 < (n i:ℝ)) (hn : Tendsto n U atTop)
    (ht : Tendsto t U (𝓝 a)) : Tendsto (fun i => bump (n i) (t i)) U (𝓝 (exp a)) := by
  have hg : Tendsto (fun i => (n i:ℝ)) U atTop := tendsto_natCast_atTop_atTop.comp hn
  let q := fun i => 1 + t i / n i
  have hq : Tendsto (fun i => (n i:ℝ) * (q i - 1)) U (𝓝 a) := by
    refine ht.congr fun i => ?_
    unfold q
    rw [add_sub_cancel_left,mul_div_cancel₀ _ (hp i).ne']
  obtain ⟨hl,he⟩ := scaled_log hp hg hq
  apply he.rexp.congr'
  filter_upwards [hl.eventually (lt_mem_nhds zero_lt_one)] with i hi
  change exp (↑(n i)*log (q i)) = (max (q i) 0)^(n i)
  rw [Real.exp_nat_mul,Real.exp_log hi,max_eq_left hi.le]

lemma bump_normalized {f g t : ℕ → ℝ} (hp : ∀ i, 0 < (n i:ℝ)) (hn : Tendsto n U atTop)
    (hf : Tendsto (fun i => f i - t i) U (𝓝 0)) (ht : Tendsto t U (𝓝 a))
    (hg : Tendsto g U (𝓝 1)) :
    Tendsto (fun i => bump (n i) (f i / g i)) U (𝓝 (exp a)) := by
  apply bump_limit hp hn
  simpa only [sub_add_cancel,zero_add,div_one] using! (hf.add ht).div hg one_ne_zero

end Pivot

end Residual

end Subthree.Frob
