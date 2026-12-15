import Subthree.WitnessCentralMass

/-! A dependent finite law on tuples, assembled from the law of a first draw and one tail law for each first value. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Sampling
variable {V : Type} [Fintype V] {k m N : ℕ} {a b c d D t ε : ℝ}
  {μ σ θ ρ : Weights V} {π₀ : Weights (Fin k → V)}
  {κ : V → Weights (Fin k → V)} {u : Fin k}

def rest (v : Fin (k+1) → V) : Fin k → V := fun i => v i.succ

omit [Fintype V] in
lemma rest_cons (x : V) (w : Fin k → V) : rest (Observe.cons x w) = w := by
  funext i
  simp [rest,Observe.cons]

def branch (θ : Weights V) (κ : V → Weights (Fin k → V)) :
    Weights (Fin (k+1) → V) where
  mass v := θ.mass (v 0) * (κ (v 0)).mass (rest v)
  nonneg v := mul_nonneg (θ.nonneg _) ((κ _).nonneg _)
  total := by
    rw [sum_tuples,sum_comm]
    simp only [rest_cons]
    simp only [Observe.cons,Fin.cons_zero,← mul_sum,Weights.total,mul_one]

lemma branch_mass (θ : Weights V) (κ : V → Weights (Fin k → V)) (x : V)
    (w : Fin k → V) :
    (branch θ κ).mass (Observe.cons x w) = θ.mass x * (κ x).mass w := by
  change θ.mass x * (κ x).mass (rest (Observe.cons x w)) = _
  rw [rest_cons]

lemma branch_mean (θ : Weights V) (κ : V → Weights (Fin k → V))
    (f : (Fin (k+1) → V) → ℝ) :
    (branch θ κ).mean f = θ.mean fun x => (κ x).mean fun w => f (Observe.cons x w) := by
  rw [Weights.mean,sum_tuples,sum_comm]
  simp only [branch_mass,Weights.mean,mul_sum,mul_assoc]


end Sampling

end Subthree
