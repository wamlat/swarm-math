import Subthree.PivotEscortTransfer

/-! The eighth moment controls the fourth moment under both laws and the entropy under the original law. -/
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

def Eighth (ν : ∀ i, Weights (V i)) (f : ∀ i, V i → ℝ) :=
  Bounded fun i => (ν i).mean fun y => (f i y)^8

lemma Eighth.fourth (hf : Eighth ν f) :
    Bounded fun i => (ν i).mean fun y => (f i y)^4 := by
  apply (Bounded.add (of_limit (tendsto_const_nhds (x := (1:ℝ)))) hf).mono
  filter_upwards with i
  rw [abs_of_nonneg ((ν i).mean_nonneg fun _ => by positivity)]
  apply ((ν i).mean_mono fun y => Slots.power_double (f i y) 4).trans_eq
  rw [Weights.mean_add,Weights.mean_const]

lemma Eighth.entropy (hf : Eighth ν f) :
    Bounded fun i => Weighted.energy (ν i) (fun y => xlog (f i y)) := by
  apply (Bounded.add (of_limit (tendsto_const_nhds (x := (1:ℝ)))) hf.fourth).mono
  filter_upwards with i
  rw [abs_of_nonneg (Weighted.energy_nn _ _)]
  apply ((ν i).mean_mono fun y => xlog_sq (f i y)).trans_eq
  rw [Weights.mean_add,Weights.mean_const]

lemma Eighth.cost (hf : Eighth ν f) : Bounded fun i => rowCost (ν i) (f i) := by
  obtain ⟨D,hD⟩ := hf.entropy
  refine ⟨√D,?_⟩
  filter_upwards [hD] with i hi
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  exact (Mixed.sq_mean _ _).trans ((le_abs_self _).trans hi)

lemma Eighth.escort (hf : Eighth ν f) (h : Penalty ν n r ξ u) :
    Bounded fun i => ((ν i).escort (1+ξ i)).mean fun y => (f i y)^4 := by
  have he : Bounded fun i => Weighted.energy (ν i) (fun y => (f i y)^4) := by
    simp only [Weighted.energy,← pow_mul]
    exact hf
  have hu := (h.transfer he).add hf.fourth.converges
  simp only [sub_add_cancel] at hu
  exact of_limit hu


end Pivot

end Residual

end Subthree.Frob
