import Subthree.PivotTests

/-! Small operator norm gives mean-square decay against scalar tests with bounded second moment. -/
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

lemma SmallOp.test (h : SmallOp X) {r f : ℕ → ℝ} (hr : Bounded r)
    (hn : ∀ i, 0 ≤ f i) (he : ∀ i c, Op (X i) c → f i ≤ c^2 * r i) :
    Tendsto f U (𝓝 0) := by
  obtain ⟨C,hc⟩ := hr
  apply Metric.tendsto_nhds.mpr
  intro ε hp
  have hu : 0 < |C|+1 := by positivity
  have ht : 0 < √(ε/(|C|+1)) := by positivity
  filter_upwards [hc,h _ ht] with i hi ho
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hn _)]
  apply (he i _ ho).trans_lt
  rw [Real.sq_sqrt (by positivity)]
  have hh : r i < |C|+1 := ((le_abs_self _).trans hi).trans_lt
    ((le_abs_self _).trans_lt (lt_add_one _))
  exact (mul_lt_mul_of_pos_left hh (div_pos hp hu)).trans_eq (div_mul_cancel₀ _ hu.ne')

lemma SmallOp.scalar_test {F : ∀ i, W i → V i → ℝ}
    (h : SmallOp (fun i => encode (μ i) (ν i) (F i))) {t : ∀ i, V i → ℝ}
    (ht : Bounded (fun i => Weighted.energy (ν i) (t i))) :
    Tendsto (fun i => Weighted.energy (μ i) (Ent.action (ν i) (F i) (t i))) U (𝓝 0) :=
  h.test ht (fun _ => Weighted.energy_nn _ _) (fun _ _ hi => op_of_encode hi _)

lemma SmallOp.multiple {F : ∀ i, W i → V i → ℝ}
    (h : SmallOp (fun i => encode (μ i) (ν i) (F i))) {t : ∀ i, I i → V i → ℝ}
    {ρ : ∀ i, Weights (I i)}
    (ht : Bounded (fun i => (ρ i).mean fun a => Weighted.energy (ν i) (t i a))) :
    Tendsto (fun i => (ρ i).mean fun a =>
      Weighted.energy (μ i) (Ent.action (ν i) (F i) (t i a))) U (𝓝 0) := by
  apply h.test ht (fun i => (ρ i).mean_nonneg fun _ => Weighted.energy_nn _ _)
  intro i c hi
  rw [← Weights.mean_scale]
  exact (ρ i).mean_mono fun a => op_of_encode hi _


end Pivot

end Residual

end Subthree.Frob
