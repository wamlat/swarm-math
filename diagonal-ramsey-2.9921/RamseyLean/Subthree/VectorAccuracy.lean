import Subthree.VectorTailCost

/-! Choose the sign truncation level first and then a positive tolerance for the spectral test. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {A B C p t : ℝ}

open Weighted
variable {f : V → ℝ} {k : W → ℝ} {D : V → I → ℝ}

lemma levels (p C B c : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t η : ℝ, 0 < t ∧ 0 < η ∧
      (η*c+(1+η)*η) + (2*t^2 * √((η*c+(1+η)*η) * C) + 2*(p*((t^2)⁻¹ * fourthCost B))) ≤ ε := by
  have ht := (((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).inv_tendsto_atTop.mul_const
    (fourthCost B)).const_mul p).const_mul 2
  simp only [zero_mul,mul_zero] at ht
  obtain ⟨t,hp,h⟩ := ((eventually_gt_atTop (0:ℝ)).and (ht.eventually (gt_mem_nhds he))).exists
  let f (a : ℝ) := (a*c+(1+a)*a) +
    (2*t^2 * √((a*c+(1+a)*a) * C) + 2*(p*((t^2)⁻¹ * fourthCost B)))
  have hh : f 0 < ε := by simpa [f] using h
  have hf : Continuous f := by unfold f; fun_prop
  have g := (((hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))).eventually
    (ge_mem_nhds hh))
  obtain ⟨η,ha,hb⟩ := (g.and (show ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x from self_mem_nhdsWithin)).exists
  exact ⟨t,η,hp,hb,ha⟩

lemma accuracy (p C B c : ℝ) (hc : 0 ≤ C) (hp : 0 ≤ p) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧
    ∀ {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
      {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {D : V → I → ℝ} {u : W → ℝ},
        Fourth μ ν L C → Op μ ν L p → (∀ y, lengthSq (D y) ≤ B) → (∀ i, 0 ≤ u i) →
        (∀ i, u i ^ 2 ≤ lengthSq (imageRow ν L D i)) →
        μ.mean u ≤ η*c+(1+η)*η → μ.mean (fun i => u i^2) ≤ ε := by
  obtain ⟨t,η,ht,ha,hb⟩ := levels p C B c he
  refine ⟨η,ha,?_⟩
  intro I W V _ _ _ _ μ ν L D u h hop hd hn hu hm
  apply (upgrade h hc hp hop ht hd hn hu).trans
  exact le_trans (add_le_add hm (add_le_add (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hm hc)) (by positivity)) le_rfl)) hb

end Subthree.Signs
