import Subthree.FourierInsert

/-! Move a fraction of the variance measure to a point mass whose
total mass can differ from that of the original measure. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

variable {r : Range} {a : Action} {v c t : ℝ}

lemma control_single (hc : c ∈ Icc 0 r.C) (hv : v ∈ Icc r.L r.W) :
    Controlled r (single v c) := by
  constructor
  · intro g hg
    exact continuous_const.mul (hg _ hc)
  intro f M hM hf
  exact (mul_le_mul_of_nonneg_left (hf _ hc) (r.low.trans hv.1)).trans
    (mul_le_mul_of_nonneg_right hv.2 hM)

lemma control_path {b : Action} (ha : Controlled r a) (hb : Controlled r b)
    (ht : t ∈ Icc (0:ℝ) 1) : Controlled r (path a b t) := by
  constructor
  · intro g hg
    exact (continuous_const.mul (ha.varies g hg)).add (continuous_const.mul (hb.varies g hg))
  intro f M hM hf
  apply le_trans (add_le_add
    (mul_le_mul_of_nonneg_left (ha.upper f M hM hf) (sub_nonneg.mpr ht.2))
    (mul_le_mul_of_nonneg_left (hb.upper f M hM hf) ht.1))
  exact le_of_eq (by ring)

lemma K_act {n : ℕ} (p : ArrayV n) (s u : ℝ) :
    K (act p) s u = ∑ i, (p.1 i:ℂ)*H (line s u) (p.2 i) := by
  apply Complex.ext <;> simp [K,act,Complex.re_sum,Complex.im_sum]

lemma K_path (a : Action) (v c t s u : ℝ) :
    K (path a (single v c) t) s u =
      K a s u + (t:ℂ)*((v:ℂ)*H (line s u) c - K a s u) := by
  apply Complex.ext <;> simp [K,path,single] <;> ring

lemma K_deriv (a : Action) (v c t s u : ℝ) :
    HasDerivAt (fun x => K (path a (single v c) x) s u)
      ((v:ℂ)*H (line s u) c - K a s u) t := by
  simp_rw [K_path]
  simpa only [Complex.ofReal_one,one_mul] using
    (((hasDerivAt_id' t).ofReal_comp.mul_const ((v:ℂ)*H (line s u) c - K a s u)).const_add (K a s u))

lemma insert_act {n : ℕ} (p : Form) (δ : ℝ) (x : ArrayV n) (a b : Action) (u : ℝ) :
    act x (fun d => insertH p δ a b d u) =
      weight u * (transform p δ a b u * K (act x) p.s u).re := by
  rw [K_act,mul_sum,Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_left_comm (transform _ _ _ _ _),Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero]
  unfold insertH
  ring

end Kernel

end Subthree.Marginal.Extreme
