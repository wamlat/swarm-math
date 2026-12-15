import Subthree.WickBlockProduct

/-! Scalar form of each bidegree. The inputs are the vector variance, matrix traces and centered measurements. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {p q : ℕ} {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {n : ℝ}
open Ent.Normal (pairVec)
variable {x : Vec I} {v b : Vec J} {T : Matrix I I ℝ} {S' : Vec (I × I)}

def likelihoodCoeff (s : ℝ) (τ u : ℕ → ℝ) (p q : ℕ) :=
  hermite (u 0) s p / p.factorial * covarianceCoeff (fun d => u (d+1)) τ q

def wickFactor (p q : ℕ) : ℝ := (1/2)^q / (p.factorial * (q.factorial:ℝ))

lemma scalar_coefficient (hp : Pᵀ = P) (hq : Qᵀ = Q) (hn : 0 < n)
    (h : T = -Quad.flatten S') (hs : P*T = T) (ht : Tᵀ = T) (hb : Q*b = b)
    {u : ℕ → ℝ} (h₀ : u 0 = ⟪√n • v,b⟫)
    (h₁ : ∀ d, u (d+1) = centeredPower (√(√n) • x) T d) (p q : ℕ) :
    wickFactor p q * ⟪√(n^(p+q)) • mixedVector p q P Q n (pairVec x v),coefficient p q b S'⟫ =
      likelihoodCoeff (‖b‖^2) (powerTrace T) u p q := by
  rw [mixed_block_product hp hq hn h,likelihoodCoeff,h₀,funext h₁,← quad_scalar hp hs ht,
    linear_hermite hq hb,normalizedQuad,wickFactor,wickScale]
  rw [show (-1/2:ℝ) = (-1)*(1/2) by ring,mul_pow]
  simp only [div_eq_mul_inv,mul_inv]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
