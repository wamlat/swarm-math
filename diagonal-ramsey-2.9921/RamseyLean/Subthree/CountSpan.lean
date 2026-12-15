import Subthree.CountTerm

/-! A count approximation is a finite linear combination of explicit centred binary match kernels. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Cells MeasureTheory Loeb
open scoped Topology Classical
variable {W : ℕ → Type} [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)}
  {n : ℕ → ℕ} {r s i : ℕ}
variable [∀ i, DecidableEq (W i)] {J : ℕ → Type} [∀ i, Fintype (J i)]
  [∀ i, DecidableEq (J i)] {Q : Partition W n}

structure CountBatch (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) where
  A : Type
  [fin : Fintype A]
  c : A → ℝ
  term : A → CountTerm μ n

attribute [instance] CountBatch.fin

def CountBatch.raw (D : CountBatch μ n) : Quad.Kernels W :=
  fun i w v => ∑ a, D.c a * (D.term a).raw i w v

theorem count_span {K : Quad.Kernels W} (h : K ∈ Submodule.span ℝ (Padded.kernels μ J Q)) :
    ∃ D : CountBatch μ n, D.raw = K := by
  obtain ⟨S,hs,hK⟩ := Submodule.mem_span_finite_of_mem_span h
  obtain ⟨c,hc⟩ := Submodule.mem_span_iff_of_fintype.mp hK
  choose T ht using fun a : ↥S => count_generator (hs a.property)
  let D : CountBatch μ n := ⟨↥S,c,T⟩
  refine ⟨D,?_⟩
  rw [← hc]
  funext i w v
  simp only [D,CountBatch.raw,ht,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  rfl

structure Series (μ : ∀ i, Weights (W i)) (n : ℕ → ℕ) where
  batch : ℕ → Bool → CountBatch μ n

end Subthree.Frob.Prefix
