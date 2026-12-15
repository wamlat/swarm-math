import Subthree.GridDomain

/-! An accuracy certificate for a column of H values suffices
to certify the transformed values for every allowed mass pair. -/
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

lemma gaussian_ok {f : Freq} (h : f.z.im ≤ 256) : f.gauss.ok = true := by
  rw [Freq.im,val,div_le_iff₀ D_pos] at h
  have hi : f.i ≤ 256*D := by exact_mod_cast h
  have hd : 0 < D := by decide
  have he : f.i^2 ≤ 32768*(2*D^2)+f.r^2 := by
    apply (Nat.pow_le_pow_left hi 2).trans
    rw [show (256*D)^2 = 32768*(2*D^2) by ring]
    exact Nat.le_add_right _ _
  simp only [Freq.gauss,PairQ.ok,Fraction.ok,Bool.and_eq_true ]
  exact ⟨decide_eq_true ⟨by positivity,he⟩,decide_eq_true ⟨by positivity,Nat.zero_le _⟩⟩

namespace Grid
variable (G : Grid)

def coordinate (k : ℕ) := (frequency G.s G.h k).gauss.code
def term (c packed k : ℕ) :=
  if c = 0 then G.coordinate k else entry G.s G.h c packed k
def Known (n c packed : ℕ) :=
  c ≤ D ∧ (c = 0 ∨ Accurate G.s G.h c n packed)

def transform (a b c packed k : ℕ) :=
  point a b (G.coordinate k) (G.term c packed k) (G.tag k)

variable {G : Grid} {n k a b c packed : ℕ}

lemma Valid.coordinate_good (h : G.Valid n) (hk : k ≤ n) :
    ‖(G.coordinate k).v - H (G.axis k) 0‖ ≤ val prec := by
  have he : (frequency G.s G.h k).z = G.axis k := frequency_eq h.s_bound _ _
  have hh := gaussian_ok (f := frequency G.s G.h k) (by
    rw [he]
    exact (h.im_mem hk).2.trans (by norm_num))
  rw [← he]
  exact (gaussian_error hh).trans (by norm_num [val,prec,D])

lemma Known.approx (h : G.Known n c packed) (hg : G.Valid n) (hk : k ≤ n) :
    ‖(G.term c packed k).v - H (G.axis k) (val c)‖ ≤ val prec := by
  rw [term]
  split
  · rename_i he
    rw [he,show val 0 = 0 by simp [val]]
    exact hg.coordinate_good hk
  rename_i he
  rw [prec_lt]
  exact (h.2.resolve_left he) k hk

lemma Known.correct (h : G.Known n c packed) (hg : G.Valid n) (hk : k ≤ n) (ha : G.Allowed a b) :
    Correct a b (G.coordinate k) (G.term c packed k) (G.tag k) (G.axis k) (val c) :=
  ⟨hg.domain hk ha,val_unit h.1,hg.tag_abs hk,hg.coordinate_good hk,h.approx hg hk⟩

theorem Known.error (h : G.Known n c packed) (hg : G.Valid n) (hk : k ≤ n) (ha : G.Allowed a b) :
    ‖phaseAt G.offset (G.freq k)*Data.atFreq ⟨val a,val b,val c⟩ G.param (G.freq k) -
      (G.transform a b c packed k).v‖ ≤ 1/250000000 := by
  have he := (h.correct hg hk ha).point_error
  rw [exactArg,tag_eq,Complex.exp_add,Complex.ofReal_neg,mul_comm] at he
  exact he

end Grid

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
