import Subthree.LikelihoodConstant

/-! The three homogeneous factors that appear on expanding a product of centered measurements. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
variable [DecidableEq I] [DecidableEq J] {P : Matrix I I ℝ}
  {T : V → Matrix I I ℝ} {x : V → Vec J} {z : V → Vec (I × I)}
  {d p q : ℕ}

inductive FactorTerm where
  | linear
  | square (d : ℕ)
  | trace (d : ℕ)

namespace FactorTerm

def rows : FactorTerm → ℕ
  | linear => 1
  | square _ => 2
  | trace _ => 0

def vectors : FactorTerm → ℕ
  | linear => 1
  | _ => 0

def matrices : FactorTerm → ℕ
  | linear => 0
  | square d | trace d => d+1

def cost (b : ℝ) : FactorTerm → ℝ
  | linear => 1
  | square d => b^d
  | trace d => b^(d+1)

def value (n : ℝ) (x : V → Vec J) (T : V → Matrix I I ℝ) (v : V)
    (w : Vec (I ⊕ J)) : FactorTerm → ℝ
  | linear => √n * ⟪readRight I J * w,x v⟫
  | square d => √n * ⟪readLeft I J * w,(T v)^(d+1)*(readLeft I J * w)⟫
  | trace d => ((T v)^(d+1)).trace

lemma cost_nn (hb : 0 ≤ b) (f : FactorTerm) : 0 ≤ f.cost b := by
  cases f <;> simp only [cost] <;> positivity

omit [Fintype V] in
theorem observable (x : V → Vec J) (z : V → Vec (I × I)) (h : ∀ i, T i = -Quad.flatten (z i))
    (hp : ∀ i, P * T i = T i) (hs : Pᵀ = P)
    (hn : 0 ≤ n) (hb : ‖P‖ ≤ b * √n) (f : FactorTerm) :
    Observable x z n f.rows f.vectors f.matrices (f.cost b)
      (fun v w => value n x T v w f) := by
  cases f <;> simp only [value,rows,vectors,matrices,cost]
  case linear => exact observable_linear x z n (R := readRight I J) readRight_op
  case square d => exact observable_quadratic x z h hp hn hb (R := readLeft I J) readLeft_op d
  case trace d => exact observable_trace (I ⊕ J) x z h hp hs hn hb d

end FactorTerm

end Subthree.Frob.Residual.Retain
