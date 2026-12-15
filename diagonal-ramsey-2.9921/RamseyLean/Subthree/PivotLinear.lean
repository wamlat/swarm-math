import Subthree.PivotIncrement

/-! Exact first variation of a product tilt and its additive remainder. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def linear (ν : Weights V) (L : W → V → ℝ) (r t : ℝ) (x : Fin k → W) (i : W) :=
  ∑ j, t * gram ν L r i (x j)

def gap (ν : Weights V) (L : W → V → ℝ) (r t : ℝ) (x : Fin k → W) (i : W) :=
  action ν L (tilt L r t x) i - linear ν L r t x i

omit [Fintype W] in
lemma gap_cons (ν : Weights V) (L : W → V → ℝ) (r t : ℝ) (x : Fin k → W) (v i : W) :
    gap ν L r t (Observe.cons v x) i =
      gap ν L r t x i + increment ν L r t x v i := by
  have he : action ν L (tilt L r t (Observe.cons v x)) i =
      action ν L (tilt L r t x) i + increment ν L r t x v i + t * gram ν L r i v := by
    simp only [action,increment,gram_eq,← mul_div_assoc]
    rw [show t * ν.mean (fun y => L i y * L v y) / r =
      t/r * ν.mean (fun y => L i y * L v y) by ring,← Weights.mean_scale,
      ← Weights.mean_add,← Weights.mean_add]
    apply congrArg ν.mean
    funext y
    simp only [tilt_cons,bump]
    ring
  rw [gap,he,gap,linear,Fin.sum_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ,linear]
  ring

end Pivot
end Subthree.Weighted

