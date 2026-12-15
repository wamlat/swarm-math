import Subthree.TransferSpan

/-! Transport of the list spaces by the original matrix and its
adjoint, with arbitrary common padding. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
open Overlaps Labels Observe
namespace Padded
variable {W V : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)]
  [∀ i, DecidableEq (J i)] {μ : ∀ i, Weights (W i)}
open Signs
variable {ν : ∀ i, Weights (V i)} {R : ∀ i, W i → V i → ℝ}
  {b B d : ℝ}

variable {r : ℕ → ℝ} {u η c : ℝ}

theorem transport (hn : Tendsto n U atTop) (A : Multiplier W V)
    (h : ∀ᶠ i in U, Weighted.Input (μ i) (ν i) (R i) (n i) (r i) u η c)
    (ha : ∀ᶠ i in U, A.T i = encode (μ i) (ν i) (R i)) :
    A.Transport (Support.span (family μ J n)) (Support.span (family ν J n)) := by
  have ht := h.mono fun _ hi => transfer_input hi
  have hp := h.mono fun _ hi => projections hi le_rfl
  constructor
  · apply Multiplier.carries
    intro X hx
    exact transfer_elem hn A.adj ht (hp.mono fun _ hh => hh.2)
      (ha.mono fun _ he => congrArg Matrix.transpose he) hx
  apply Multiplier.carries
  intro X hx
  have hm : ∀ᶠ i in U, A.T i = (encode (ν i) (μ i) (Weighted.flip (R i)))ᵀ := by
    filter_upwards [ha] with i hi
    rw [hi]
    ext x y
    simp only [encode,Matrix.transpose_apply,Matrix.of_apply,Weighted.flip,mul_comm (√((μ i).mass x))]
  exact transfer_elem hn A (ht.mono fun _ hh => hh.transpose)
    (hp.mono fun _ hh => hh.1) hm hx

def factor (h : ∀ᶠ i in U, Weighted.Input (μ i) (ν i) (R i) (n i) (r i) u η c) :
    Multiplier W V where
  T i := encode (μ i) (ν i) (R i)
  C := √(Weighted.cost u η c)
  nn := Real.sqrt_nonneg _
  bound := h.mono fun _ hi => encode_op hi.op hi.budget.le

theorem factor_transport (hn : Tendsto n U atTop)
    (h : ∀ᶠ i in U, Weighted.Input (μ i) (ν i) (R i) (n i) (r i) u η c) :
    (factor h).Transport (Support.span (family μ J n)) (Support.span (family ν J n)) :=
  transport hn _ h (Eventually.of_forall fun _ => rfl)

end Padded
end Subthree.Frob
