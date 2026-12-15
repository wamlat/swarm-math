import Subthree.RetentionProjectionPair

/-! The coordinates used in the projection include the cell constant. It absorbs the offset in every centered square. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}

abbrev Feature (I J : Type) := Unit ⊕ (J ⊕ (I × I))

def entryVec (c : ℝ) : Vec Unit := Tensor.vec fun _ => c

def feature (n : ℝ) (P : Matrix I I ℝ) (u : Vec I) (v : Vec J) : Vec (Feature I J) :=
  pairVec (entryVec 1) (pairVec (√n • v)
    ((1/√2) • (√n • Quad.lifted u - Quad.vectorize P)))

def constantTest (I J : Type) (c : ℝ) : Vec (Feature I J) := pairVec (entryVec c) 0

def linearTest (I : Type) (n : ℝ) (z : Vec J) : Vec (Feature I J) :=
  pairVec 0 (pairVec ((1/√n) • z) 0)

def squareTest (J : Type) (n : ℝ) (P : Matrix I I ℝ) (y : Vec I) : Vec (Feature I J) :=
  pairVec (entryVec (⟪Quad.vectorize P,Quad.lifted y⟫ / √n))
    (pairVec 0 ((√2/√n) • Quad.lifted y))

lemma entry_inner (c d : ℝ) : ⟪entryVec c,entryVec d⟫ = c*d := by
  simp [entries,entryVec,Tensor.vec]

lemma constant_test (n c : ℝ) (P : Matrix I I ℝ) (u : Vec I) (v : Vec J) :
    ⟪feature n P u v,constantTest I J c⟫ = c := by
  simp [feature,constantTest,pair_inner,entry_inner]

lemma linear_test (hn : 0 < n) (P : Matrix I I ℝ) (u : Vec I) (v z : Vec J) :
    ⟪feature n P u v,linearTest I n z⟫ = ⟪z,v⟫ := by
  simp only [feature,linearTest,pair_inner,inner_zero_right,zero_add,add_zero,
    real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm z v]
  field_simp

lemma square_test (hn : 0 < n) (P : Matrix I I ℝ) (u y : Vec I) (v : Vec J) :
    ⟪feature n P u v,squareTest J n P y⟫ = ⟪y,u⟫^2 := by
  simp only [feature,squareTest,pair_inner,entry_inner,inner_zero_right,zero_add,
    real_inner_smul_left,real_inner_smul_right,inner_sub_left,Quad.lifted_inner]
  rw [real_inner_comm y u]
  field_simp
  ring

end Subthree.Frob.Residual.Retain
