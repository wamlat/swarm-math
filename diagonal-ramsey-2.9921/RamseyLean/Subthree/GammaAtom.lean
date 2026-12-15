import Subthree.GammaPacket

/-! The cap two on the tilted scale follows exactly from the cap one
on the original scale. A zero scale contributes to the Gaussian. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

open Kernel

variable {s c w : ℝ}

lemma rescale_pos (hs : s ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    0 < 1-c*base s :=
  sub_pos.mpr ((mul_le_of_le_one_left (base_range hs).1 hc.2).trans_lt (base_range hs).2)

def rescale (s c : ℝ) := -(c*(1-s))/(1-c*base s)

lemma rescale_cap (hs : s ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    |rescale s c| ≤ 2 := by
  have h := rescale_pos hs hc
  rw [rescale,abs_div,abs_neg,abs_of_nonneg (mul_nonneg hc.1 (sub_nonneg.mpr hs.2.le)),
    abs_of_pos h,div_le_iff₀ h,base]
  linarith only [hc.2]

lemma factor_line (hs : s ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (u : ℝ) :
    1-(c:ℂ)*Kernel.line s u = ((1-c*base s:ℝ):ℂ)*linear (rescale s c) u := by
  have h := Complex.ofReal_ne_zero.mpr (rescale_pos hs hc).ne'
  unfold Kernel.line linear rescale
  push_cast at h ⊢
  field_simp
  ring

lemma zero_pack (s : ℝ) (hw : 0 ≤ w) :
    Pack (fun u => Complex.exp ((w:ℂ)*H (Kernel.line s u) 0)) := by
  refine ⟨w*(base s)^2/2,w*(1-s)^2/2,w*base s*(1-s),[],by positivity,by simp [Legal],?_⟩
  intro u
  simp only [H_zero,carrier,packet,List.map_nil,List.prod_nil,mul_one,Kernel.line]
  congr 1
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

lemma gamma_pack (hs : s ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (hw : 0 ≤ w) :
    Pack (fun u => Complex.exp ((w:ℂ)*H (Kernel.line s u) c)) := by
  by_cases hn : c = 0
  · exact hn.symm ▸ zero_pack s hw
  refine ⟨w*(-Real.log (1-c*base s)-c*base s)/c^2,0,-w*c*(1-s)/c^2,
    [(w/c^2,rescale s c)],le_rfl,?_,?_⟩
  · simpa [Legal] using And.intro (show 0 ≤ w/c^2 by positivity) (rescale_cap hs hc)
  intro u
  simp only [H_log (strip hs u) hc hn,factor_line hs hc,
    Complex.log_ofReal_mul (rescale_pos hs hc) (linear_ne _ _),carrier,packet,
    List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,gamma,← Complex.exp_add]
  congr 1
  unfold Kernel.line
  push_cast
  ring

lemma act_pack {r : Range} {n : ℕ} {x : ArrayV n} (hr : r.C ≤ 1) (hx : x ∈ allowed r n)
    (hs : s ∈ Ico (0:ℝ) 1) : Pack (fun u => Complex.exp (K (act x) s u)) := by
  simp only [K_act,Complex.exp_sum]
  exact Pack.prod (f := fun i u => Complex.exp ((x.1 i:ℂ)*H (Kernel.line s u) (x.2 i))) Finset.univ
    fun i => gamma_pack hs (limit_range hr (hx.2.1 i)) (hx.1 i)


end Inverse

end Subthree.Marginal.Extreme
