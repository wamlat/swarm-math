import Subthree.LoebSimultaneous

/-! Finite approximations with uniform relative error and a common integrable majorant. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable {f : ∀ i, W i → ℝ} {g : Point W → ℝ} {x : Point W} {C δ : ℝ}

structure Grid (δ : ℝ) where
  L : Type
  [fin : Fintype L]
  encode : ℝ → L
  decode : L → ℝ
  bound : ∀ x, |decode (encode x)| ≤ 2 * |x|
  error : ∀ x, |x - decode (encode x)| ≤ δ * (1 + x^2)

attribute [instance] Grid.fin

lemma grid_exists (hd : 0 < δ) : Nonempty (Grid δ) := by
  obtain ⟨S,hs,hq⟩ := Tensor.Rooted.quantize (pow_pos hd 2)
  choose v hv he using hq
  have hr (x : ℝ) : |x - v x| ≤ δ * (1 + x^2) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,mul_pow]
    exact (he x).trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg x]) (sq_nonneg δ))
  let r (x : ℝ) := if |v x| ≤ 2 * |x| then v x else 0
  let _ := (hs.insert 0).fintype
  have hm (x : ℝ) : r x ∈ insert 0 S := by
    unfold r
    split
    · exact Set.mem_insert_of_mem 0 (hv x)
    · exact Set.mem_insert _ _
  refine ⟨⟨↥(insert 0 S),fun x => ⟨r x,hm x⟩,Subtype.val,?_,?_⟩⟩
  · intro x
    change |r x| ≤ _
    unfold r
    split
    · assumption
    · rw [abs_zero]; positivity
  intro x
  change |x - r x| ≤ _
  unfold r
  split
  · exact hr x
  · rename_i h
    rw [sub_zero]
    have ht := abs_sub_abs_le_abs_sub (v x) x
    rw [abs_sub_comm (v x)] at ht
    linarith [hr x]

end Subthree.Frob.Loeb
