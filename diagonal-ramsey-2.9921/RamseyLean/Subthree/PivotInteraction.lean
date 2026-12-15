import Subthree.PivotEntropyStep

/-! Entropy interactions vanish by independence and the small operator norm. -/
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

open Observe
variable {k : ℕ} {f : Fin k → ∀ i, W i → V i → ℝ}
  {a₀ b₀ : Fin k → ∀ i, V i → Vec (W i)}

open Ent

variable {T : ∀ i, W i → V i → ℝ} {G : ∀ i, I i → V i → ℝ} {ρ : ∀ i, Weights (I i)}

lemma Powers.entropy (hp : Powers μ ν T) :
    Bounded (fun i => (μ i).mean fun w =>
      Weighted.energy (ν i) (fun y => xlog (T i w y))) := by
  apply (Bounded.add (of_limit (tendsto_const_nhds (x := (1:ℝ)))) (hp 2)).mono
  filter_upwards with i
  rw [abs_of_nonneg ((μ i).mean_nonneg fun _ => Weighted.energy_nn _ _)]
  exact xlog_mean _ _ _

lemma interaction_limit (ho : SmallOp (fun i => encode (μ i) (ν i)
    (fun w y => T i w y - 1))) (hp : Powers ρ ν G) :
    Tendsto (fun i => interaction (μ i) (ν i) (ρ i) (T i) (G i)) U (𝓝 0) :=
  ho.multiple hp.entropy

lemma single_op {x : ∀ i, V i → Vec (W i)}
    (h : Expansion ν n (fun i => column (μ i) (T i)) (fun i => base (μ i)) x)
    (hn : Tendsto n U atTop) :
    SmallOp (fun i => encode (μ i) (ν i) (fun w y => T i w y - 1)) := by
  simp_rw [encode_column,column_center]
  exact (h.op hn).transpose


end Pivot

end Residual

end Subthree.Frob
