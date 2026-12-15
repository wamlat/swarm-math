import Subthree.CountPadding

/-! Record each generator of the count space with its two binary lists and their actual small partition. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable [∀ i, DecidableEq (W i)] {J : ℕ → Type} [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {Q : Partition W n}

structure CountTerm (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) where
  data : ListPair μ n
  part : Partition W n
  good : ∀ j, (data.rows j).Suitable part

variable (T : CountTerm μ n)

abbrev CountTerm.left := T.data.rows true

abbrev CountTerm.right := T.data.rows false

lemma CountTerm.same : T.right.μ = T.left.μ :=
  (T.data.law false).trans (T.data.law true).symm

def CountTerm.raw : Quad.Kernels W :=
  fun i w v => T.left.matchKernel T.right i w v -
    T.left.forecastKernel T.right T.part T.part i w v

theorem count_generator {K : Quad.Kernels W} (h : K ∈ Padded.kernels μ J Q) :
    ∃ T : CountTerm μ n, T.raw = K := by
  obtain ⟨s,R,S,hr,hs,br,bs,hp,hq,rfl⟩ := h
  let d : ListPair μ n := ⟨Padded.Common s,(fun j => if j then R else S),
    by intro j; cases j <;> assumption,by intro j; cases j <;> assumption⟩
  let T : CountTerm μ n := ⟨d,Q,by intro j; cases j <;> assumption⟩
  refine ⟨T,?_⟩
  funext i w v
  change R.matchKernel S i w v - R.forecastKernel S Q Q i w v = _
  rw [Lists.forecast_eq,hr,hs]
  rfl

end Subthree.Frob.Prefix
