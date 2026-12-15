import Subthree.CliqueSmallMass

/-! Fixed positive degree and bias parameters for any exponential atom bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace ES
variable {V : Type} [Fintype V] [DecidableEq V]
  {C : Colour V} {W Q S Y Z : Finset V} {μ : Weights V}
  {N k : ℕ} {j : Bool} {p a b c d t δ ε : ℝ}

lemma small_rate (hc : 0 < c) :
    ∃ p d : ℝ, 0 < p ∧ p < 1 ∧ 0 < d ∧ d ≤ 1/2 ∧ rate p d < c := by
  have hx : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hp : ∀ᶠ p : ℝ in 𝓝[>] 0, 0 < p := self_mem_nhdsWithin
  have hs := (((hx.const_sub 1).log (by norm_num)).neg.add
    ((hx.const_add 1).log (by norm_num)))
  simp only [sub_zero,add_zero,log_one,neg_zero] at hs
  obtain ⟨p,hp₁,hp₂,hp₃⟩ := (hp.and ((hx.eventually (gt_mem_nhds zero_lt_one)).and
    (hs.eventually (gt_mem_nhds hc)))).exists
  have ht := ((hx.const_mul 16).mul_const (log p)).const_sub (-log (1-p)+log (1+p))
  rw [mul_zero,zero_mul,sub_zero] at ht
  obtain ⟨d,hd,hd',hr⟩ := (hp.and ((hx.eventually (ge_mem_nhds
    (by norm_num : (0:ℝ)<1/2))).and (ht.eventually (gt_mem_nhds hp₃)))).exists
  exact ⟨p,d,hp₁,hp₂,hd,hd',hr⟩

lemma decays (ha : a < 0) (b : ℝ) :
    Tendsto (fun n : ℕ => exp (a*n - b)) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => a*n) atTop atBot :=
    tendsto_const_nhds.neg_mul_atTop ha hn
  have he := (Real.tendsto_exp_atBot.comp ht).div_const (exp b)
  simpa only [Function.comp_apply,exp_sub,zero_div] using he

lemma atom_small (hc : 0 < c) (hd : 0 < d) :
    ∀ᶠ n : ℕ in atTop, exp (-c*n) ≤ d := by
  simpa only [sub_zero] using (decays (neg_lt_zero.mpr hc) 0).eventually (ge_mem_nhds hd)

end ES

end Subthree
