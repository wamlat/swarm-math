import Subthree.LikelihoodDeviation

/-! A homogeneous row observable with a controlled coefficient tensor. Its normalized cost multiplies under products. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (prodVec productRows kron_product)
open scoped Classical
variable {L : Type} [Fintype L] {p q d e r₁ r₂ : ℕ} {a c : ℝ}
  {x : V → Vec I} {z : V → Vec J} {u : V → Vec K} {v : V → Vec L}
variable {f g : V → Vec K → ℝ} {U : V → Vec (Fin d → K)} {Y : V → Vec (Fin e → K)}

def pureWord (d : ℕ) (w : Vec K) := word fun _ : Fin d => w

def Realizes (x : V → Vec I) (z : V → Vec J) (n : ℝ) (p q : ℕ) (b : ℝ)
    (U : V → Vec (Fin d → K)) (f : V → Vec K → ℝ) : Prop :=
  Form x z p q (b * √(n^(p+q))) U ∧ ∀ i w, f i w = ⟪pureWord d w,U i⟫

omit [Fintype V] in
theorem Realizes.mul (h : Realizes x z n p q b U f)
    (k : Realizes x z n r₁ r₂ c Y g) (hn : 0 ≤ n) :
    Realizes x z n (p+r₁) (q+r₂) (b*c)
      (fun i => box (glue finSumFinEquiv K) (U i) (Y i))
      (fun i w => f i w * g i w) := by
  constructor
  · have hm := h.1.box k.1 (glue finSumFinEquiv K)
    rw [show p+r₁+(q+r₂) = p+q+(r₁+r₂) by omega,pow_add,Real.sqrt_mul (by positivity),
      mul_mul_mul_comm b c]
    exact hm
  intro i w
  simp only [h.2,k.2,pureWord]
  rw [word_split (finSumFinEquiv (m := d) (n := e)) (fun _ => w),box_inner]

end Subthree.Frob.Residual.Retain
