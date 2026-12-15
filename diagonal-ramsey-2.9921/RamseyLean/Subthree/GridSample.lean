import Subthree.VertexPair

/-! A single orientation flag assigns the frequency weights to the
second table. The optional phase is already part of the grid. -/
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

open Tables

def mult (rev : Bool) (h k : ℕ) :=
  if rev then Weight.trueVal h k else 1

def fixed (rev : Bool) (h k : ℕ) :=
  if rev then Weight.code h k else D

def slack (q : ℕ) := val q/250000000 + 3/(Packed.den:ℝ)
def upper (q : ℕ) := q + 1000000000

lemma mult_nn (rev : Bool) (h k : ℕ) : 0 ≤ mult rev h k := by
  rw [mult]
  split
  · exact coeff_nn (by positivity) _
  exact zero_le_one

lemma fixed_le {h : ℕ} (hh : h ≤ 150) (rev : Bool) (k : ℕ) : val (fixed rev h k) ≤ 1 := by
  rw [fixed]
  split
  · exact Weight.code_le hh k
  norm_num [val,D]

lemma fixed_error {h : ℕ} (hh : h ≤ 150) (rev : Bool) (k : ℕ) :
    |mult rev h k - val (fixed rev h k)| ≤ 1/10^18 := by
  rw [mult,fixed]
  split
  · exact Weight.weight_error hh k
  norm_num [val,D]

lemma mult_le {h : ℕ} (hh : h ≤ 150) (rev : Bool) (k : ℕ) :
    mult rev h k ≤ val (upper (fixed rev h k)) := by
  have he := (abs_le.mp (fixed_error hh rev k)).2
  have hu (q : ℕ) : val (upper q) = val q + 1/10^18 := by
    rw [upper,val,Nat.cast_add,add_div,val]
    norm_num [D]
  rw [hu]
  linarith only [he]

namespace Grid
variable (G : Grid)

def factor (rev : Bool) (k : ℕ) :=
  (mult rev G.h k:ℂ)*phaseAt G.offset (G.freq k)

def sample (rev : Bool) (a b c packed k : ℕ) :=
  Digit.store (fixed rev G.h k) (G.transform a b c packed k)

lemma factor_norm (rev : Bool) (k : ℕ) : ‖G.factor rev k‖ = mult rev G.h k := by
  rw [factor,norm_mul,phase_norm,mul_one,Complex.norm_of_nonneg (mult_nn _ _ _)]

variable {G : Grid} {n k a b c packed : ℕ}

theorem Known.sample_small (h : G.Known n c packed) (hb : G.Bounded a b)
    (hg : G.Valid n) (hh : G.h ≤ 150) (hk : k ≤ n) (rev : Bool) :
    (G.sample rev a b c packed k).Small :=
  Digit.store_small (h.transform_le hb hg hk) (fixed_le hh _ _)

theorem Known.sample_error (h : G.Known n c packed) (hb : G.Bounded a b)
    (hg : G.Valid n) (hh : G.h ≤ 150) (hk : k ≤ n) (rev : Bool) :
    ‖G.factor rev k * Complex.exp ((Data.mk (val a) (val b) (val c)).cgf (G.axis k)) -
      (G.sample rev a b c packed k).v‖ ≤ slack (fixed rev G.h k) := by
  rw [factor,mul_assoc]
  exact Digit.weighted_error (h.transform_le hb hg hk) (fixed_le hh rev k)
    (h.error hg hk hb.allowed) (fixed_error hh rev k) (hb.target_le hg hk h.1)

end Grid

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
