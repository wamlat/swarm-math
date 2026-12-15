import Subthree.SingletonProjection

/-! Small rank on the grouped coordinate times quadratic rank on one ordinary coordinate is negligible at the second-power scale. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] 
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

open Grouping

open Localize.Fork (same_op same_size joinInput identity_op)
open Quad (kron kron_op)
variable {E H : Type} [Fintype E] [DecidableEq E] [Fintype H] [DecidableEq H]
  {g : B ⊕ C ≃ A} {z y : Seq (Slots A I)} {r : ℕ}
  {M₀ N₀ : ∀ i, Mats I J i}

variable [∀ i, DecidableEq (J i)] {y : ∀ i, W i → Vec (J i)}
  {v : ∀ i, W i → Vec (K i)} {t : ℝ}
open Coupling
open Localize (form)

theorem singleton_test (hd : 0 < d) (hM : 0 < M)
    (hh : ∀ᶠ i in U, 0 < (n i:ℝ) ∧ energy (μ i) (y i) ≤ d*n i)
    (hu : ∀ᶠ i in U, gramMoment (μ i) (x i) 4 ≤ M ∧ gramMoment (μ i) (v i) 4 ≤ M)
    (h : MatrixLight n 2 (fun i => form (μ i) 1 (x i) (y i) (v i)))
    (X : Test K L) (hx : Thin n 1 X) :
    Tendsto (fun i => ‖form (μ i) 1 (x i) (y i) (v i) *
      kron (1 : Mats J J i) (X.val i)‖) U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let t := (ε/2)^4/(d*M)
  have ht : 0 < t := by unfold t; positivity
  have hc : t*d*M ≤ (ε/2)^4 := by unfold t; rw [mul_assoc,div_mul_cancel₀ _ (by positivity)]
  obtain ⟨Q,hq,hy⟩ := choose_ordinary ht hd hh
  have hs := h (Q.tensor X) (hq.tensor_thin hx)
  filter_upwards [hh,hu,hy,X.bound,hs.eventually (gt_mem_nhds (half_pos he))]
    with i hi hf hg ho hl
  rw [Real.dist_eq,sub_zero,abs_norm]
  apply (compare_test hf.1 hi.2 hf.2 hi.1 ht hg ho (half_pos he) hc).trans_lt
  exact (add_lt_add_right hl _).trans_eq (add_halves _)

end Retain

end Residual

end Subthree.Frob
