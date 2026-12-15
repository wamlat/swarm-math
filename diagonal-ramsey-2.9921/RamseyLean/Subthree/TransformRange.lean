import Subthree.VertexCap

/-! Range guarantees for all the unweighted complex entries. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Grid
variable (G : Grid)

def target (a b c k : ℕ) :=
  phaseAt G.offset (G.freq k)*Data.atFreq ⟨val a,val b,val c⟩ G.param (G.freq k)

variable {G : Grid} {n k a b c packed : ℕ}

lemma target_norm (G : Grid) (a b c k : ℕ) : ‖G.target a b c k‖ =
    ‖Complex.exp ((Data.mk (val a) (val b) (val c)).cgf (G.axis k))‖ := by
  rw [target,norm_mul,phase_norm,one_mul]
  rfl

lemma Bounded.target_le (hb : G.Bounded a b) (hg : G.Valid n)
    (hk : k ≤ n) (hc : c ≤ D) : ‖G.target a b c k‖ ≤ 27 := by
  have h := hg.domain hk hb.allowed
  rw [target_norm,Complex.norm_exp]
  have he := Real.exp_nat_mul 1 3
  rw [Nat.cast_ofNat,mul_one] at he
  apply (Real.exp_le_exp.mpr (le_trans _ (hb.height_le hg hk))).trans
  · rw [he]
    exact (pow_le_pow_left₀ (exp_pos _).le Real.exp_one_lt_three.le 3).trans_eq (by norm_num)
  rw [Data.cgf_re,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (height_bound h.strip start) (val_pos _))
    (mul_le_mul_of_nonneg_left (height_bound h.strip (val_unit hc)) (val_pos _))

lemma Known.transform_le (h : G.Known n c packed) (hb : G.Bounded a b)
    (hg : G.Valid n) (hk : k ≤ n) : ‖(G.transform a b c packed k).v‖ ≤ 28 := by
  apply (norm_le_norm_sub_add _ (G.target a b c k)).trans
  rw [norm_sub_rev]
  exact (add_le_add (h.error hg hk hb.allowed) (hb.target_le hg hk h.1)).trans (by norm_num)

lemma Known.shrink {l : ℕ} (h : G.Known n c packed) (hl : l ≤ n) : G.Known l c packed :=
  ⟨h.1,h.2.imp_right fun hh k hk => hh k (hk.trans hl)⟩

lemma Valid.shrink {l : ℕ} (h : G.Valid n) (hl : l ≤ n) : G.Valid l :=
  ⟨h.tilt,(Nat.mul_le_mul_left _ hl).trans h.freq,h.up,h.down⟩

end Grid

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
