import Subthree.SymmetricApprox

/-! Approximate a function of a symmetric coefficient matrix by
operators in the coefficient algebra. The two errors are controlled
in different norms, so there is no dimension loss in polynomial
approximation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (J i)]

namespace Coeff
variable {F : Coeff J} {q : ∀ i, Axes (J i)} {d : ∀ i, J i → ℝ}

theorem Approximates.capped (h : F.Approximates n (fun i => (q i).mat (d i)))
    {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ X ∈ F.carrier, ∃ Y : ∀ i, Mats J J i, ∀ᶠ i in U,
      Op (X i) (1 + 1/δ) ∧ Op (X i-Y i) ε ∧
        ‖Y i - (q i).capped δ (d i)‖ ≤ ε*(n i:ℝ) := by
  let C := 2*(1/δ)^3
  have hc : 0 < C := by unfold C; positivity
  obtain ⟨B,hb,hs,ht⟩ := h.symmetric (fun i => (q i).symm _)
    (by positivity : 0 < ε^2/C)
  choose r e hr using fun i => axes (B i) (hs i)
  have hb' : (fun i => (r i).mat (e i)) ∈ F.carrier := by rwa [funext hr]
  obtain ⟨X,hx,hu⟩ := F.continuous hb' (cap_continuous hd) (lt_min he zero_lt_one)
  refine ⟨X,hx,fun i => (r i).capped δ (e i),?_⟩
  filter_upwards [hu,ht] with i hi hj
  have hm : Op (X i - (r i).capped δ (e i)) (min ε 1) := hi
  refine ⟨?_,Op.weaken hm (min_le_left _ _),?_⟩
  · intro K _ Z
    have ho := Op.add (Op.weaken hm (min_le_right _ _)) ((r i).capped_op hd (e i)) Z
    rwa [sub_add_cancel] at ho
  rw [norm_sub_rev]
  apply le_of_sq_le_sq _ (by positivity)
  apply ((q i).capped_error (r i) hd (d i) (e i)).trans
  rw [hr,mul_pow]
  apply (mul_le_mul_of_nonneg_left hj hc.le).trans_eq
  rw [← mul_assoc,mul_div_cancel₀ _ hc.ne']

end Coeff
end Subthree.Frob
