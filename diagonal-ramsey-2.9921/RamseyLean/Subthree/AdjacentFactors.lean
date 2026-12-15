import Subthree.PoleProducts

/-! Separate the integral and fractional contributions on an interval.
The extra numerator at its left endpoint allows concatenation. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def Factors (a b : ℝ) (A : ℝ → ℂ) :=
  ∃ M P, Mix a b M ∧ Poles P ∧ ∀ u, A u = linear a u * M u * P u

def Approx (a b : ℝ) (A : ℝ → ℂ) :=
  ∃ F : ℕ → ℝ → ℂ, (∀ n, Factors a b (F n)) ∧
    ∀ u, Tendsto (fun n => F n u) atTop (𝓝 (A u))

variable {a b c : ℝ} {A B : ℝ → ℂ}

lemma Factors.ratio (ha : a ≤ c) (hb : c ≤ b) :
    Factors a b (fun u => linear a u / linear c u) :=
  ⟨_,_,Mix.single (σ := c) ⟨ha,hb⟩,Poles.one,fun u => by simp [simple,div_eq_mul_inv]⟩

lemma Factors.one (h : a ≤ b) : Factors a b (fun _ => 1) := by
  have he : (fun u => linear a u / linear a u) = fun _ => 1 :=
    funext fun u => div_self (linear_ne a u)
  exact he ▸ Factors.ratio le_rfl h

lemma Factors.append (h : Factors a b A) (k : Factors b c B) :
    Factors a c (fun u => A u * B u) := by
  obtain ⟨M,P,hm,hp,he⟩ := h
  obtain ⟨N,Q,hn,hq,hf⟩ := k
  refine ⟨_,_,hm.chain hn,hp.mul hq,?_⟩
  intro u
  simp only [he,hf]
  ring

lemma Factors.mul (h : Factors a b A) (k : Poles B) :
    Factors a b (fun u => A u * B u) := by
  obtain ⟨M,P,hm,hp,he⟩ := h
  exact ⟨_,_,hm,hp.mul k,fun u => by simp only [he,mul_assoc]⟩

lemma Factors.zero (h : Factors 0 2 A) :
    ∃ M P, Mix 0 2 M ∧ Poles P ∧ ∀ u, A u = M u * P u := by
  obtain ⟨M,P,hm,hp,he⟩ := h
  exact ⟨M,P,hm,hp,fun u => by simp [he,linear]⟩

lemma Factors.bound (h : Factors 0 2 A) (u : ℝ) : ‖A u‖ ≤ 1 := by
  obtain ⟨M,P,hm,hp,he⟩ := h.zero
  rw [he,norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hp.bound u)).trans (hm.bound u)

lemma Factors.good (h : Factors 0 2 A) (k : Factors 0 2 B) {s D : ℝ}
    (hs : s ∈ Ico (0:ℝ) 1) (hd : 0 < D) :
    Good (fun u => baseFn s D u * (A u * B (-u))) := by
  obtain ⟨M,P,hm,hp,he⟩ := h.zero
  obtain ⟨N,Q,hn,hq,hf⟩ := k.zero
  have hn' : Mix (-2) 0 (fun u => N (-u)) := by simpa only [neg_zero] using hn.reflect
  have hg := (hp.mul hq.reflect).good ((hn'.chain hm).closed hs hd)
  have ht : (fun u => baseFn s D u * (A u * B (-u))) =
      fun u => baseFn s D u * (N (-u) * linear 0 u * M u) * (P u * Q (-u)) := by
    funext u
    simp only [he,hf,show linear 0 u = 1 by simp [linear]]
    ring
  rw [ht]
  exact hg


end Inverse

end Subthree.Marginal.Extreme
