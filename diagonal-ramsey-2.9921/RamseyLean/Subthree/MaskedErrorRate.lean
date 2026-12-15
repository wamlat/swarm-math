import Subthree.PowerDecay

/-! The two cross terms in the deletion estimate grow at most as fast in degree as the product of the density bounds. -/
noncomputable section
namespace Subthree
open Real Filter
open scoped Topology

namespace Rates
variable {f g : ℕ → ℝ} {a b : ℝ}

open Ent
variable {h : ℕ → ℝ}

lemma Degree.plus (hf : Degree f a) (ha : 0 ≤ a) (c : ℝ) :
    Degree (fun n => f n+c) a :=
  hf.add ((Degree.const c).weaken ha)

lemma Degree.logBound (hf : Degree f a) (ha : 0 ≤ a) (u δ : ℝ) :
    Degree (fun n => Ent.logBound u δ (f n)) a :=
  ((Degree.const 1).weaken ha).add ((hf.plus ha 3).div (C u δ))

lemma Degree.cross (hf : Degree f a) (hg : Degree g b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : Slow h) (P : ℝ) :
    Degree (fun n => Ent.cross P (f n) (g n) (h n)) (a+b) :=
  (((hf.add (hh.degree.weaken ha)).mul (((hg.plus hb 1).scale P).scale 2)).plus
    (add_nonneg ha hb) 1).scale P

lemma Degree.err (hf : Degree f a) (hg : Degree g b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : Slow h) (u δ c : ℝ) :
    Degree (fun n => Ent.err u δ c (f n) (g n) (h n)) (a+b) := by
  have h₁ := hf.logBound ha u δ
  have h₂ := hg.logBound hb u δ
  have h₃ := h₂.cross h₁ hb ha hh (Ent.scale u δ c)
  rw [add_comm b a] at h₃
  exact (h₁.cross h₂ ha hb hh (Ent.scale u δ c)).add h₃

theorem masked_rapid (hf : Slow f) (hg : Degree g (1/2)) (hh : Slow h) (u δ c : ℝ) :
    Rapid (fun n => Ent.err u δ c (f n) (g n) (h n) / n) :=
  (hf.degree.err hg le_rfl (by norm_num) hh u δ c).div_nat.rapid (by norm_num)


end Rates

end Subthree
