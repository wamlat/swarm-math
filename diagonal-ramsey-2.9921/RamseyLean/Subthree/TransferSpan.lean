import Subthree.SpanTransport

/-! Apply the finite estimates along the fixed ultrafilter.
Neither the list width nor the moment constant can depend on the index. -/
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

theorem transfer_elem (hn : Tendsto n U atTop) (A : Multiplier V W)
    (ht : ∀ᶠ i in U, TransferTest (μ i) (ν i) (R i) b B)
    (hp : ∀ᶠ i in U, Bounds (ν i) (μ i) (Weighted.flip (R i)) (n i) b d)
    (ha : ∀ᶠ i in U, A.T i = (encode (μ i) (ν i) (R i))ᵀ)
    {X : Generator W J n} (hx : X ∈ family μ J n) :
    (A.left J).lift X.elem ∈ Support.span (family ν J n) := by
  obtain ⟨k,C,hx⟩ := hx
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨δ,a,hδ,hd,hc,hr⟩ := transfer_accuracy k b B C (half_pos (pow_pos he 2))
  have hs := ((ht.and hp).and hx).mono fun _ hi =>
    hi.2.transfer hi.1.1 hi.1.2 hc hδ hd
  obtain ⟨Y,hY⟩ := witnesses hs
  obtain ⟨Z,hz,rfl⟩ := realize (hY.mono fun _ hi => hi.1)
  refine ⟨(-(d*C)) • Z.elem,Submodule.smul_mem _ _ (Submodule.subset_span ⟨Z,hz,rfl⟩),?_⟩
  have hu : ∀ᶠ i in U, (n i:ℝ)⁻¹ * ‖A.T i * X.T i - (-(d*C)) • Z.T i‖^2 ≤ ε^2/2 := by
    filter_upwards [hY,ha,hn.eventually hr] with i hi hi' hi''
    rw [hi']
    exact hi.2.trans hi''
  exact lt_of_pow_lt_pow_left₀ 2 he.le ((A.dist_sq X Z _ hu).trans_lt
    (half_lt_self (pow_pos he 2)))

end Padded
end Subthree.Frob
