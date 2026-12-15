import Subthree.Scales

/-! Variance ranges in Section 57. At a common endpoint either
adjacent range is sufficient. -/
noncomputable section
namespace Subthree.Marginal
open MeasureTheory

inductive Band where
  | b0 | b1 | b2 | b3 | b4 | b5
deriving DecidableEq

namespace Band

def L : Band → ℝ
  | b0 => 0 | b1 => 0.055 | b2 => 0.140 | b3 => 0.235 | b4 => 0.285 | b5 => 0.340

def U : Band → ℝ
  | b0 => 0.055 | b1 => 0.140 | b2 => 0.235 | b3 => 0.285 | b4 => 0.340 | b5 => 5

def cap : Band → ℝ
  | b0 => 0.332 | b1 => 0.530 | b2 => 0.686 | b3 => 0.755 | b4 => 0.825 | b5 => 1

theorem cover {y : ℝ} (hn : 0 ≤ y) (hy : y ≤ 5) :
    ∃ b : Band, b.L ≤ y ∧ y ≤ b.U := by
  rcases le_total y 0.055 with h|h
  · exact ⟨b0,hn,h⟩
  rcases le_total y 0.140 with k|k
  · exact ⟨b1,h,k⟩
  rcases le_total y 0.235 with m|m
  · exact ⟨b2,k,m⟩
  rcases le_total y 0.285 with n|n
  · exact ⟨b3,m,n⟩
  rcases le_total y 0.340 with p|p
  · exact ⟨b4,n,p⟩
  exact ⟨b5,p,hy⟩

lemma correct (b : Band) : b.cap = 1 ∨ 0 ≤ b.cap ∧ 2*b.U ≤ b.cap^2 := by
  cases b <;> norm_num [cap,U]

lemma scale {ν : Measure ℝ} (b : Band) (d : Spectrum ν)
    (hv : V ν ≤ b.U) (h : ∀ i, d.c i ≤ 1) (i : ℕ) : d.c i ≤ b.cap := by
  rcases b.correct with he|⟨hn,hb⟩
  · rw [he]; exact h i
  have hh := d.individual i
  nlinarith

end Band
end Subthree.Marginal
