import Subthree.Observe

/-! Conditional law on a finite partition. Empty-mass cells use the
uniform law within the cell. This convention makes the projection
idempotent everywhere, including at vertices of weight zero. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Ent
open scoped Topology

namespace Observe
variable {W L B : Type} [Fintype W] [DecidableEq W] [Fintype L] [Fintype B]
  {μ : Weights W} {z w : W → W} {f g : W → ℝ}

def part (z : W → W) (i : W) := univ.filter fun j => z j = z i

lemma part_mem (z : W → W) (i j : W) : j ∈ part z i ↔ z j = z i := by
  simp [part]

lemma part_self (z : W → W) (i : W) : i ∈ part z i := (part_mem _ _ _).mpr rfl

def weight (μ : Weights W) (z : W → W) (i : W) := ∑ j ∈ part z i, μ.mass j

lemma part_known (z : W → W) : Known z (part z) := by
  intro i j h; simp [part,h]

lemma weight_known (μ : Weights W) (z : W → W) : Known z (weight μ z) := by
  intro i j h; rw [weight,weight,part_known z i j h]

lemma weight_le (μ : Weights W) (z : W → W) (i : W) :
    μ.mass i ≤ weight μ z i := single_le_sum (fun j _ => μ.nonneg j) (part_self z i)

lemma weight_positive {i : W} (hi : 0 < μ.mass i) (z : W → W) :
    0 < weight μ z i := hi.trans_le (weight_le μ z i)

def prob (μ : Weights W) (z : W → W) (i j : W) :=
  if j ∈ part z i then
    if 0 < weight μ z i then μ.mass j / weight μ z i else ((part z i).card:ℝ)⁻¹
  else 0

def law (μ : Weights W) (z : W → W) (i : W) : Weights W where
  mass := prob μ z i
  nonneg j := by
    unfold prob
    split
    · split
      · exact div_nonneg (μ.nonneg _) (by positivity)
      positivity
    exact le_rfl
  total := by
    simp only [prob,← sum_filter,filter_mem_eq_inter,univ_inter]
    by_cases h : 0 < weight μ z i
    · simp only [h,ite_true,← sum_div]
      exact div_self h.ne'
    have hp : 0 < ((part z i).card:ℝ) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨i,part_self _ _⟩)
    simp only [h,ite_false,sum_const,nsmul_eq_mul,mul_inv_cancel₀ hp.ne']

lemma law_known (μ : Weights W) (z : W → W) : Known z (law μ z) := by
  intro i j h
  have he : prob μ z i = prob μ z j := by
    funext v
    simp only [prob,part_known z i j h,weight_known μ z i j h]
  unfold law
  congr

lemma supported (μ : Weights W) (z : W → W) (i j : W)
    (hj : 0 < (law μ z i).mass j) : z j = z i := by
  by_contra hn
  simp [law,prob,part_mem,hn] at hj

lemma law_mass (μ : Weights W) (z : W → W) {i j : W}
    (hi : 0 < μ.mass i) (h : z j = z i) :
    (law μ z i).mass j = μ.mass j / weight μ z i := by
  simp [law,prob,part_mem,h,weight_positive hi z]

lemma law_ac {i : W} (hi : 0 < μ.mass i) (hw : Refines w z) :
    AC (law μ w i) (law μ z i) := by
  intro j hj
  have he := supported μ w i j hj
  rw [law_mass μ w hi he] at hj
  rw [law_mass μ z hi (hw j i he)]
  exact div_pos (by simpa using (lt_div_iff₀ (weight_positive hi w)).mp hj) (weight_positive hi z)

lemma balance (μ : Weights W) (z : W → W) (i j : W) :
    μ.mass i * (law μ z i).mass j = μ.mass j * (law μ z j).mass i := by
  by_cases h : z j = z i
  · have he := weight_known μ z j i h
    by_cases hp : 0 < weight μ z i
    · simp only [law,prob,part_mem,h,he,hp,ite_true]
      ring
    have hi := le_antisymm ((weight_le μ z i).trans (not_lt.mp hp)) (μ.nonneg _)
    have hj := le_antisymm ((weight_le μ z j).trans (he.trans_le (not_lt.mp hp))) (μ.nonneg _)
    rw [hi,hj,zero_mul,zero_mul]
  simp [law,prob,part_mem,h,Ne.symm h]

end Observe
end Subthree
