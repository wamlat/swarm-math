import Subthree.LikelihoodAtom

/-! Tensor representation of any monomial in the homogeneous factors. -/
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
namespace FactorTerm

def rowDegree (fs : List FactorTerm) := (fs.map rows).sum
def linDegree (fs : List FactorTerm) := (fs.map vectors).sum
def matDegree (fs : List FactorTerm) := (fs.map matrices).sum
def expense (b : ℝ) (fs : List FactorTerm) := (fs.map (cost b)).prod

def product (n : ℝ) (x : V → Vec J) (T : V → Matrix I I ℝ) (fs : List FactorTerm)
    (v : V) (w : Vec (I ⊕ J)) :=
  (fs.map (value n x T v w)).prod

lemma expense_nn (hb : 0 ≤ b) (fs : List FactorTerm) : 0 ≤ expense b fs := by
  induction fs with
  | nil => exact zero_le_one
  | cons f fs ih => exact mul_nonneg (cost_nn hb f) ih

omit [Fintype V] in
theorem observable_product (x : V → Vec J) (z : V → Vec (I × I))
    (h : ∀ i, T i = -Quad.flatten (z i)) (hp : ∀ i, P * T i = T i)
    (hs : Pᵀ = P) (hn : 0 ≤ n) (hb : ‖P‖ ≤ b * √n) (fs : List FactorTerm) :
    Observable x z n (rowDegree fs) (linDegree fs) (matDegree fs) (expense b fs)
      (product n x T fs) := by
  induction fs with
  | nil => exact observable_one (I ⊕ J) x z n
  | cons f fs ih =>
    simpa only [rowDegree,linDegree,matDegree,expense,product,List.map_cons,
      List.sum_cons,List.prod_cons] using!
      (observable x z h hp hs hn hb f).mul ih hn

end FactorTerm

end Subthree.Frob.Residual.Retain
