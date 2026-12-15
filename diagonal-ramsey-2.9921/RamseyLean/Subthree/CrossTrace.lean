import Subthree.ListDual

/-! The mixed products of the quadratic and list generators have vanishing normalized trace norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Quad
open Overlaps Tensor

variable {V W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  {μ : ∀ i, Weights (W i)} {x y : ∀ i, W i → Vec (I i)}

variable [∀ i, DecidableEq (J i)]

theorem Family.cross_trace (hx : Family μ n x) (hn : Tendsto n U atTop)
    {Y : Generator W J n} (hy : Y ∈ Padded.family μ J n) :
    TraceSmall n (I := IJ I) (J := J) (fun i => (matrix μ x x i)ᵀ * Y.T i) := by
  obtain ⟨k,C,h⟩ := hy
  choose L hL X hX using fun i => list_dual (μ i) (x i) (Y.T i) (n i) k C
  let : ∀ i, Fintype (L i) := hL
  have hf : SmallFrame n X k := h.mono fun i hi => ⟨(hX i hi).1,(hX i hi).2.1⟩
  intro ε he
  let δ := ε / ((k:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have ht := ((hx.eighth hn hf).const_mul ((δ^3)⁻¹)).const_add (δ * k)
  have hu : δ*k + (δ^3)⁻¹ * 0 < ε := by
    rw [mul_zero,add_zero]
    exact (mul_lt_mul_of_pos_left (lt_add_one (k:ℝ)) hd).trans_eq
      (div_mul_cancel₀ ε (by positivity))
  filter_upwards [h,ht.eventually (gt_mem_nhds hu)] with i hi hb
  rw [trace_iff (by positivity),one_div]
  exact ((hX i hi).2.2 δ hd).trans (le_of_lt hb)

theorem disjoint (hn : Tendsto n U atTop)
    {A : Generator W (IJ I) n} {B : Generator W J n}
    (ha : A ∈ family μ I n) (hb : B ∈ Padded.family μ J n) : A.Disjoint B := by
  obtain ⟨x,hx,he⟩ := ha
  rw [Generator.Disjoint,he]
  exact hx.cross_trace hn hb

theorem spaces (hn : Tendsto n U atTop) :
    Generator.generated (family μ I n) ≤ (Generator.generated (Padded.family μ J n))ᗮ :=
  Generator.spaces_orthogonal hn (fun _ ha _ hb => disjoint hn ha hb)

end Quad
end Subthree.Frob
