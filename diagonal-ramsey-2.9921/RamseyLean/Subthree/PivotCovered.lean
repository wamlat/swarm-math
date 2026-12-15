import Subthree.PivotTypicalCompare

/-! Along a typical row, any capped product below the surviving exponential is covered by the two graph multipliers. -/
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

variable {t z l v d α β κ : ℕ → ℝ}

lemma covered (hp : ∀ i, 0 < (n i:ℝ)) (hn : Tendsto n U atTop)
    (ht : Bounded t) (hz : Bounded z)
    (hl : Tendsto (fun i => l i - t i) U (𝓝 0))
    (hv : Tendsto (fun i => v i - z i) U (𝓝 0))
    (ha : Tendsto α U (𝓝 1)) (hb : Tendsto β U (𝓝 1)) (hd : Bounded d)
    (hk : ∀ᶠ i in U, κ i ≤ d i * exp (t i + z i)) :
    Cells.AtMost (fun i => κ i - d i *
      (bump (n i) (l i / α i) * bump (n i) (v i / β i))) 0 := by
  have h₁ := bump_normalized hp hn hl ht.converges ha
  have h₂ := bump_normalized hp hn hv hz.converges hb
  have he := (ht.converges.add hz.converges).rexp
  have hs := (hd.converges.mul he).sub (hd.converges.mul (h₁.mul h₂))
  rw [Real.exp_add,sub_self] at hs
  apply (Cells.AtMost.of_tendsto hs).mono
  filter_upwards [hk] with i hi
  exact sub_le_sub hi le_rfl

end Pivot

end Residual

end Subthree.Frob
