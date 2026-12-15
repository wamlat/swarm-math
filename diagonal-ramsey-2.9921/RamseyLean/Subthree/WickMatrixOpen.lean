import Subthree.WickPairContraction

/-! Three matrix contractions, with zero, one and two distinguished slots. -/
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
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

def quadWick (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) :=
  repeatSum n (entry T) (fun u => evaluate P X (doubledSlots u))

def oneOpen (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) : Vec K :=
  Tensor.vec fun i => repeatSum n (entry T) (fun u => evaluate P X (headSlot i (doubledSlots u)))

def twoOpen (P : Matrix K K ℝ) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) : Matrix K K ℝ :=
  Matrix.of fun i j => repeatSum n (entry T)
    (fun u => evaluate P X (headSlot i (headSlot j (doubledSlots u))))

omit [DecidableEq K] in
lemma quad_zero (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) :
    quadWick P X T 0 = 1 := by
  rw [quadWick,repeat_empty,eval_empty hp]

omit [DecidableEq K] in
lemma quad_split (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) :
    quadWick P X T (n+1) = ∑ i, ∑ j, T i j * twoOpen P X T n i j := by
  rw [quadWick,repeat_split _ _ 0,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  change T i j * _ = T i j * _
  congr 1
  symm
  apply repeat_congr
  intro u
  apply eval_rename hp (exposePair true 0)
  rintro (_|a)
  · rw [expose_first,endpoint_first]
    rfl
  exact (congrFun (endpoint_tail true 0 (i,j) u) a).symm

end Chaos

end Subthree.Frob.Residual.Retain
