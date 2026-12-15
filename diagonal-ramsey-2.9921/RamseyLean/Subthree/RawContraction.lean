import Subthree.RawMoment

/-! The full output and the partial contractions of the initial table agree with the ordinary multilinear ones. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

open Tensor Coupling Overlaps Observe Residual

variable {A W I J K : Type} [Fintype A] [DecidableEq A] [Fintype W] [Fintype I]
  [Nonempty I] [Fintype J] [Fintype K] {μ : Weights W} {t u v : W → Table A I}
  {Z : Matrix J (A → I) ℝ} {B C D S : Finset A} {R T : Finset (Finset A)}
  {a b c d H N L₀ : ℝ} {G F : ℕ → ℝ} {r : ℕ}

variable {X : A → W → Vec I} {i j : A}

def evaluate (Z : Matrix J (A → I) ℝ) (X : A → W → Vec I) (w : W) :=
  Z * word (fun i => X i w)

def partialCost (μ : Weights W) (Z : Matrix J (A → I) ℝ) (X : A → W → Vec I)
    (S : Finset A) :=
  energy μ (fun w => slice Z S * partialWord X S w)

omit [Fintype W] [Fintype J] in
lemma finish_raw (Z : Matrix J (A → I) ℝ) (X : A → W → Vec I) (w : W) :
    finish Z (rawTable X w) = evaluate Z X w := by
  ext j k
  cases k
  rw [finish,output_apply,evaluate,Matrix.mul_apply]
  apply sum_congr rfl
  intro x _
  change Z j x * oneRow (rawTable X) univ w (pick univ x) () = _
  rw [raw_row,partial_pick]
  rfl

lemma single_raw (μ : Weights W) (Z : Matrix J (A → I) ℝ) (X : A → W → Vec I)
    (S : Finset A) :
    single μ (rawTable X) Z S = partialCost μ Z X S := by
  rw [single,raw_row,partialCost]

end Slots

end Subthree.Frob
