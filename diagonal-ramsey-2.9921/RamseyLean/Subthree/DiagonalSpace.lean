import Subthree.LimitSpace

/-! A common diagonal choice preserves any further constraints on
the finite representatives. Completeness follows without taking
a second quotient or adjoining ideal elements. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]

def allowance (m : ℕ) := 1/((m:ℝ)+1)

lemma allowance_pos (m : ℕ) : 0 < allowance m := by unfold allowance; positivity

lemma allowance_limit : Tendsto allowance atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

def close (x : ℕ → Seq H) (m i : ℕ) :=
  ∀ j ≤ m, dist ((x j).val i) ((x m).val i) ≤
    dist (image (x j)) (image (x m)) + allowance m

lemma close_often (x : ℕ → Seq H) (m : ℕ) : ∀ᶠ i in U, close x m i := by
  have h : ∀ᶠ i in U, ∀ j ∈ range (m+1),
      dist ((x j).val i) ((x m).val i) ≤
        dist (image (x j)) (image (x m)) + allowance m := by
    rw [eventually_all_finset]
    intro j _
    exact (image_dist (x j) (x m)).eventually (ge_mem_nhds
      (lt_add_of_pos_right _ (allowance_pos m)))
  exact h.mono fun _ hi j hj => hi j (mem_range.mpr (Nat.lt_succ_of_le hj))

variable {x : ℕ → Seq H} {k : ℕ → ℕ}

lemma close_bound (hx : CauchySeq (fun m => image (x m)))
    (hk : Tendsto k U atTop) (hf : ∀ᶠ i in U, close x (k i) i) :
    Controlled (fun i => (x (k i)).val i) := by
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx 1 one_pos
  obtain ⟨C,hC⟩ := (x N).controlled.bound
  apply Controlled.of_bound (C := 2+C)
  filter_upwards [hf,hC,hk.eventually (eventually_ge_atTop N),
    (allowance_limit.comp hk).eventually (ge_mem_nhds zero_lt_one)] with i hi hc hn he
  have hl := (hi N hn).trans (add_le_add (hN N le_rfl (k i) hn).le he)
  rw [dist_comm] at hl
  rw [← dist_zero_right]
  apply (dist_triangle _ ((x N).val i) _).trans
  rw [dist_zero_right]
  linarith only [hl,hc]

lemma close_converges (hx : CauchySeq (fun m => image (x m)))
    (hk : Tendsto k U atTop) (hf : ∀ᶠ i in U, close x (k i) i)
    {y : Seq H} (hy : ∀ i, y.val i = (x (k i)).val i) :
    Tendsto (fun m => image (x m)) atTop (𝓝 (image y)) := by
  rw [Metric.tendsto_atTop]
  intro ε he
  have hp : 0 < ε/3 := by positivity
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx _ hp
  refine ⟨N,fun m hm => ?_⟩
  apply lt_of_le_of_lt (b := ε/3+ε/3) _ (by linarith)
  apply le_of_tendsto (image_dist (x m) y)
  filter_upwards [hf,hk.eventually (eventually_ge_atTop m),
    (allowance_limit.comp hk).eventually (ge_mem_nhds hp)] with i hi hn ht
  rw [hy]
  exact (hi m hn).trans (add_le_add (hN m hm (k i) (hm.trans hn)).le ht)

theorem diagonal (hx : CauchySeq (fun m => image (x m)))
    (p : ℕ → ℕ → Prop) (hp : ∀ m, ∀ᶠ i in U, p m i) :
    ∃ (k : ℕ → ℕ) (y : Seq H), Tendsto k U atTop ∧
      (∀ᶠ i in U, p (k i) i) ∧ (∀ i, y.val i = (x (k i)).val i) ∧
      Tendsto (fun m => image (x m)) atTop (𝓝 (image y)) := by
  obtain ⟨k,hk,_,h⟩ := select (fun m i => close x m i ∧ p m i)
    (fun m => (close_often x m).and (hp m))
  let y := Seq.mk _ (close_bound hx hk (h.mono fun _ hi => hi.1))
  exact ⟨k,y,hk,h.mono (fun _ hi => hi.2),fun _ => rfl,
    close_converges hx hk (h.mono fun _ hi => hi.1) (fun _ => rfl)⟩

instance complete : CompleteSpace (Space H) := by
  apply Metric.complete_of_cauchySeq_tendsto
  intro u hu
  choose x hx using fun i => representative (u i)
  have he : u = fun i => image (x i) := funext fun i => (hx i).symm
  rw [he] at hu ⊢
  obtain ⟨_,y,_,_,_,hy⟩ := diagonal hu (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
  exact ⟨image y,hy⟩

end Subthree.Ultra
