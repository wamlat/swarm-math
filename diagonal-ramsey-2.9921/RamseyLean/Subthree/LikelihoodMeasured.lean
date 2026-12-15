import Subthree.RunHomogeneousTransfer

/-! Index the measurements by zero for the linear shift and positive integers for the centered quadratic powers. -/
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

def measure (n : ℝ) (x : V → Vec J) (T : V → Matrix I I ℝ)
    (v : V) (w : Vec (I ⊕ J)) : ℕ → ℝ
  | 0 => value n x T v w linear
  | d+1 => value n x T v w (square d) - value n x T v w (trace d)

def combined (n : ℝ) (x : V → Vec J) (T : V → Matrix I I ℝ) (ds : List ℕ)
    (fs : List FactorTerm) (v : V) (w : Vec (I ⊕ J)) :=
  (ds.map (measure n x T v w)).prod * product n x T fs v w

omit [Fintype V] in
lemma combined_zero (n : ℝ) (x : V → Vec J) (T : V → Matrix I I ℝ)
    (ds : List ℕ) (fs : List FactorTerm) :
    combined n x T (0 :: ds) fs = combined n x T ds (linear :: fs) := by
  funext v w
  simp only [combined,List.map_cons,List.prod_cons,measure,product]
  ring

omit [Fintype V] in
lemma combined_shift (n : ℝ) (x : V → Vec J) (T : V → Matrix I I ℝ)
    (ds : List ℕ) (fs : List FactorTerm) (d : ℕ) :
    combined n x T ((d+1) :: ds) fs =
      combined n x T ds (square d :: fs) - combined n x T ds (trace d :: fs) := by
  funext v w
  simp only [combined,List.map_cons,List.prod_cons,measure,product,Pi.sub_apply]
  ring

end FactorTerm

end Subthree.Frob.Residual.Retain
