import Subthree.LoebDoubleCard

/-! Gaussian moment recursion for any finite real linear combination of the coordinates. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {J Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {H : J → Ω → ℝ}
  [Fintype A] [DecidableEq A] [Fintype B]
variable (c : B → ℝ) (j : B → J)

theorem GaussianMoments.step (h : GaussianMoments ν H) (n : ℕ) :
    (∫ ω, linear c j H ω ^ (n+2) ∂ν) =
      (n+1 : ℝ) * (∫ ω, linear c j H ω ^ 2 ∂ν) * (∫ ω, linear c j H ω ^ n ∂ν) := by
  let A := Fin (n+2)
  let a : A := 0
  have he := h.toMomentLaw.linear_moment c j A
  have hc : Fintype.card A = n+2 := Fintype.card_fin _
  rw [hc] at he
  rw [he]
  simp_rw [fun s => h.pairs (j ∘ s) a,mul_sum]
  rw [sum_comm]
  change (∑ q ∈ doubles a, _) = _
  have hs (q : A → Prop) (hq : q ∈ doubles a) : Fintype.card (Subtype q) = 2 :=
    (mem_filter.mp hq).2
  refine Eq.trans (sum_congr (g := fun _ => (∫ ω, linear c j H ω ^ 2 ∂ν) *
    (∫ ω, linear c j H ω ^ n ∂ν)) rfl fun q hq => ?_) ?_
  · rw [h.toMomentLaw.split_sum c j q,Fintype.card_subtype_compl,hs q hq,hc,Nat.add_sub_cancel]
  · rw [sum_const,doubles_card,hc]
    simp [nsmul_eq_mul,mul_assoc]

end Subthree.Frob.Loeb
