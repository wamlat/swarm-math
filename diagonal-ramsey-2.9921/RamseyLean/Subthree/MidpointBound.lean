import Subthree.NodeMoments

/-! Replace the nodes one at a time by the midpoint. Each replacement
costs at most the half-width times a bound of the next order. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Span

def Bounds (s : Span) (z : ℂ) (n : ℕ) (K : ℝ) :=
  ∀ l : List ℝ, l.length = n → (∀ a ∈ l, a ∈ s.region) → ‖mixed z l‖ ≤ K

variable {s : Span} {z : ℂ} {n : ℕ} {K L : ℝ}

lemma Bounds.nn (h : s.Bounds z n K) : 0 ≤ K := by
  apply (norm_nonneg _).trans (h (List.replicate n s.mid) List.length_replicate _)
  intro a ha
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
  exact s.mid_mem

lemma Bounds.minimum (h : s.Bounds z n K) (hh : s.Bounds z n L) :
    s.Bounds z n (min K L) :=
  fun l hl hm => le_min (h l hl hm) (hh l hl hm)

lemma bare (s : Span) (hz : z.re ∈ Ico (0:ℝ) 1) (n : ℕ) :
    s.Bounds z n (s.crude z n) := by
  rintro l rfl hl
  exact s.mixed_bound hz hl

lemma move_mid (z : ℂ) (a : ℝ) (l r : List ℝ) :
    mixed z (l++a::r) = mixed z (a::(l++r)) :=
  mixed_perm z List.perm_middle

lemma Bounds.replace (h : s.Bounds z (n+1) K) (hz : z.re ∈ Ico (0:ℝ) 1)
    (l r : List ℝ) (hn : l.length+r.length = n)
    (hl : ∀ a ∈ l, a ∈ s.region) (hr : ∀ a ∈ r, a ∈ s.region) :
    ‖mixed z (l++r) - mixed z (List.replicate l.length s.mid ++ r)‖ ≤
      (l.length:ℝ)*(s.radius*K) := by
  induction l generalizing r with
  | nil => simp
  | cons a l ih =>
    have ha := hl a List.mem_cons_self
    have ht : ∀ b ∈ l, b ∈ s.region := fun _ hb => hl _ (List.mem_cons_of_mem _ hb)
    have hs : ∀ b ∈ s.mid::r, b ∈ s.region := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact s.mid_mem
      exact hr b hb
    have hf : ∀ b ∈ l++r, b ∈ s.region :=
      fun b hb => (List.mem_append.mp hb).elim (ht b) (hr b)
    have hi := ih (s.mid::r) (by simp only [List.length_cons] at hn ⊢; omega) ht hs
    rw [move_mid,move_mid] at hi
    have hj : ‖mixed z (a::s.mid::(l++r))‖ ≤ K := by
      apply h _ (by simp only [List.length_cons,List.length_append] at hn ⊢; omega)
      intro b hb
      rcases List.mem_cons.mp hb with rfl|hb
      · exact ha
      rcases List.mem_cons.mp hb with rfl|hb
      · exact s.mid_mem
      exact hf b hb
    have hg := (mixed_lip hz (s.subset ha) (s.subset s.mid_mem)
      (fun _ hb => s.subset (hf _ hb)) hj).trans
      (mul_le_mul_of_nonneg_right (s.mid_dist ha) h.nn)
    simp only [List.length_cons,List.cons_append,List.replicate_succ,Nat.cast_add,Nat.cast_one]
    apply (norm_sub_le_norm_sub_add_norm_sub _ (mixed z (s.mid::(l++r))) _).trans
    exact (add_le_add hg hi).trans_eq (by ring)

lemma Bounds.improve (h : s.Bounds z (n+1) K) (hz : z.re ∈ Ico (0:ℝ) 1) :
    s.Bounds z n (‖mixed z (List.replicate n s.mid)‖+(n:ℝ)*(s.radius*K)) := by
  rintro l rfl hl
  have he := h.replace hz l [] (by simp) hl (by simp)
  simp only [List.append_nil] at he
  rw [norm_sub_rev] at he
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add le_rfl he)

end Span

end Cells

end Sampling

end Subthree.Marginal.Extreme
