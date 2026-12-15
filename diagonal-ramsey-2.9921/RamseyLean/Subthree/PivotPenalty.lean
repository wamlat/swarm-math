import Subthree.PivotLogIdentity

/-! The identities for a varying column penalty and its bounded score. -/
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

structure Penalty (ν : ∀ i, Weights (V i)) (n : ℕ → ℕ) (r ξ : ℕ → ℝ) (u : ℝ) : Prop where
  grows : Tendsto n U atTop
  pos : ∀ i, 0 < r i
  nonneg : ∀ i, 0 ≤ ξ i
  scale : ∀ i, r i * (1 + ξ i) = n i
  rate : ∀ i, r i * ξ i = u
  bound : Bounded fun i => Weighted.energy (ν i) (score (ν i) (n i) (ξ i))

variable (h : Penalty ν n r ξ u)
include h

lemma Penalty.power (i : ℕ) : 0 < (n i:ℝ) := by
  rw [← h.scale i]
  exact mul_pos (h.pos i) (by linarith only [h.nonneg i])

lemma Penalty.real_grows : Tendsto (fun i => (n i:ℝ)) U atTop :=
  tendsto_natCast_atTop_atTop.comp h.grows

lemma Penalty.exponent : Tendsto r U atTop := by
  apply tendsto_atTop.mpr
  intro z
  filter_upwards [h.real_grows.eventually (eventually_ge_atTop (z+u))] with i hi
  linarith only [hi,h.scale i,h.rate i]

lemma Penalty.small : Tendsto ξ U (𝓝 0) := by
  apply (h.exponent.const_div_atTop u).congr
  intro i
  exact (div_eq_iff (h.pos i).ne').mpr ((h.rate i).symm.trans (mul_comm _ _))

lemma Penalty.fraction : Tendsto (fun i => r i / (n i:ℝ)) U (𝓝 1) := by
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub (h.real_grows.const_div_atTop u)
  rw [sub_zero] at ht
  apply ht.congr
  intro i
  rw [← div_self (h.power i).ne',← sub_div,← h.scale i,← h.rate i]
  ring


end Pivot

end Residual

end Subthree.Frob
