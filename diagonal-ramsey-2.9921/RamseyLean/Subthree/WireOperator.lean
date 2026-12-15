import Subthree.WireMatrix

/-! A three-map contraction has operator norm at most the product of the three bounds. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Trim
open Retain
open Localize.Fork (same_size same_op identity_op)
open Quad (kron flatten kron_op)
variable {U H Z : Type} [Fintype U] [Fintype H] [Fintype Z] {d q t ε δ : ℝ}
  {F : Matrix (I × K) J ℝ} {G : Matrix U (L × V) ℝ} {D : Matrix L K ℝ}

omit [Fintype J] [Fintype U] in
lemma wire_factor [DecidableEq I] [DecidableEq V] (F : Matrix (I × K) J ℝ)
    (D : Matrix L K ℝ) (G : Matrix U (L × V) ℝ) :
    wire F D G = kron (1 : Matrix I I ℝ) G *
      Slots.relabel (kron (kron (1 : Matrix I I ℝ) D * F) (1 : Matrix V V ℝ))
        (Equiv.prodAssoc I L V) (Equiv.refl _) := by
  ext ⟨i,u⟩ ⟨j,v⟩
  rw [thread_entry,Fintype.sum_prod_type,wire,Matrix.of_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_eq_single_of_mem v (mem_univ _)]
  · change _ = G u (l,v) * ((kron (1 : Matrix I I ℝ) D * F) (i,l) j * (1 : Matrix V V ℝ) v v)
    rw [Matrix.one_apply_eq,mul_one,thread_entry]
  intro w _ h
  change G u (l,w) * ((kron (1 : Matrix I I ℝ) D * F) (i,l) j * (1 : Matrix V V ℝ) w v) = _
  rw [Matrix.one_apply_ne h,mul_zero,mul_zero]

theorem wire_op (hf : Op F a) (hd : Op D b) (hg : Op G c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Op (wire F D G) (c*(b*a)) := by
  classical
  rw [wire_factor]
  have hr : Op (kron (kron (1 : Matrix I I ℝ) D * F) (1 : Matrix V V ℝ)) (b*a) := by
    intro _ _ Z
    simpa only [mul_one] using kron_op (thread_op hf hd hb) (identity_op V)
      (mul_nonneg hb ha) zero_le_one Z
  intro _ _ M
  exact thread_op (Slots.relabel_op hr (mul_nonneg hb ha) _ _) hg hc M

end Trim

end Residual

end Subthree.Frob
