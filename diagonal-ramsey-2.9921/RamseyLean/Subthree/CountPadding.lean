import Subthree.RunPathIndependent

/-! Empty lists allow even a sequence of empty approximations to be indexed by all natural numbers. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}

def emptyRows (μ : ∀ i, Weights (W i)) (hn : Tendsto n U atTop) :
    Lists W (fun _ => Empty) n where
  μ := μ
  f _ _ _ := 0
  k := 1
  C := 1
  valid := by
    filter_upwards [hn.eventually (eventually_gt_atTop 0)] with i hi
    refine ⟨hi,by decide,one_pos,by simp,fun _ _ => le_rfl,
      fun _ _ => zero_le_one,fun a => isEmptyElim a,fun _ => by simp,?_⟩
    intro t _ p hp
    simp [partialSum,zero_pow hp.ne',Weights.mean]

def padding (μ : ∀ i, Weights (W i)) (hn : Tendsto n U atTop) : ListPair μ n where
  L _ := Empty
  rows _ := emptyRows μ hn
  law _ := rfl
  binary _ _ _ l := isEmptyElim l

end Subthree.Frob.Prefix
