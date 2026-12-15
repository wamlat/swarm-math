import Subthree.MinimumExpectation
import Subthree.FourierExtreme

/-! Parameters of all 69 independent-law inequalities. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


lemma limit_low (b : Band) : 0 ≤ b.L := by cases b <;> norm_num [Band.L]
lemma cap_low (b : Band) : 0 ≤ b.cap := by cases b <;> norm_num [Band.cap]
lemma cap_high (b : Band) : b.cap ≤ 1 := by cases b <;> norm_num [Band.cap]

def wide (b : Band) : Range := ⟨b.L,5,1,limit_low b,zero_le_one⟩
def narrow (b : Band) : Range := ⟨b.L,b.U,b.cap,limit_low b,cap_low b⟩
def unitRange : Range := ⟨0,1,1,le_rfl,zero_le_one⟩
def nullRange : Range := ⟨0,0,0,le_rfl,le_rfl⟩

lemma pair_limits : pairs.all (fun w => decide (w.i < 50 ∧ w.j < 50)) = true := by
  decide +kernel

lemma solo_limits : solo.all (fun w => decide (w.i < 1000)) = true := by
  decide +kernel

lemma pair_range (w : PairRow) (h : w ∈ pairs) :
    w.s ∈ Ico (0:ℝ) 1 ∧ w.t ∈ Ico (0:ℝ) 1 := by
  obtain ⟨hi,hj⟩ := of_decide_eq_true (List.all_eq_true.mp pair_limits w h)
  unfold PairRow.s PairRow.t
  exact ⟨⟨by positivity,(div_lt_one (by norm_num)).mpr (by exact_mod_cast hi)⟩,
    ⟨by positivity,(div_lt_one (by norm_num)).mpr (by exact_mod_cast hj)⟩⟩

lemma solo_range (w : SoloRow) (h : w ∈ solo) : w.s ∈ Ico (0:ℝ) 1 := by
  have hi := of_decide_eq_true (List.all_eq_true.mp solo_limits w h)
  unfold SoloRow.s
  exact ⟨by positivity,(div_lt_one (by norm_num)).mpr (by exact_mod_cast hi)⟩

def pairForm (w : PairRow) (h : w ∈ pairs) : Form :=
  ⟨w.s,w.t,w.z,0,(pair_range w h).1,(pair_range w h).2⟩

def soloForm (w : SoloRow) (h : w ∈ solo) : Form :=
  ⟨w.s,0,w.z,w.z/2,solo_range w h,⟨le_rfl,zero_lt_one⟩⟩

lemma pair_score (w : PairRow) (h : w ∈ pairs) (x : ℝ × ℝ) :
    w.score x = ENNReal.ofReal (payoff (pairForm w h) x) := by
  simp [payoff,PairRow.score,pairForm]

lemma solo_score (w : SoloRow) (h : w ∈ solo) (x : ℝ) :
    w.score x = ENNReal.ofReal (payoff (soloForm w h) (x,0)) := by
  simp [payoff,SoloRow.score,soloForm,show w.z/2+w.z/2 = w.z by ring,
    add_assoc]

def point : Spectrum (Measure.dirac 0) where
  g := 0
  c := fun _ => 0
  hg := le_rfl
  hc := fun _ => le_rfl
  int := integrable_dirac (by simp)
  zero := by simp
  sq := integrable_dirac (by simp)
  total := by simp [V]
  transform := by
    intro t _ _
    exact ⟨0,by simp [atom],by simp⟩
  pole := by
    intro t _ _ n h
    norm_num at h

lemma point_valid : Valid nullRange point := by
  exact ⟨by simp [nullRange,V],fun _ => le_rfl⟩

lemma no_pattern_needed (p : Form) (q : Range) : Pattern p nullRange q := by
  intro n x _ y _
  refine ⟨⟨fun _ => 0,?_,?_,?_,?_,?_⟩⟩
  · simp [nullRange]
  · simp [nullRange]
  · simp [SignOrder]
  · simp [FewZeros,nullRange]
  · simp

end Kernel

end Subthree.Marginal.Extreme
