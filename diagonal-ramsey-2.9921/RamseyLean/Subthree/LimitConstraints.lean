import Subthree.LimitMaps

/-! Closedness of sets specified by finite representatives. The
witnesses themselves can live outside the Hilbert spaces. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

variable {H : ℕ → Type} [∀ n, SeminormedAddCommGroup (H n)]
  [∀ n, InnerProductSpace ℝ (H n)]

def HasRep (P : ∀ i, H i → Prop) (v : Space H) : Prop :=
  ∃ x : Seq H, image x = v ∧ ∀ᶠ i in U, P i (x.val i)

theorem closed_reps (P : ∀ i, H i → Prop) :
    IsClosed {v : Space H | HasRep P v} := by
  apply isClosed_of_closure_subset
  intro v hv
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hv
  choose x hx hp using (show ∀ m, HasRep P (u m) from hu)
  have he : u = fun m => image (x m) := funext fun m => (hx m).symm
  rw [he] at ht
  obtain ⟨k,y,_,hy,he',hl⟩ := diagonal ht.cauchySeq (fun m i => P i ((x m).val i)) hp
  exact ⟨y,tendsto_nhds_unique hl ht,hy.mono fun i hi => (he' i).symm ▸ hi⟩

variable {A : ℕ → Type}

theorem realize (F : ∀ i, A i → H i) (P : ℕ → ∀ i, A i → Prop) (v : Space H)
    (h : ∀ m, ∃ (x : Seq H) (a : ∀ i, A i), dist (image x) v ≤ allowance m ∧
      (∀ i, x.val i = F i (a i)) ∧ ∀ᶠ i in U, ∀ l ≤ m, P l i (a i)) :
    ∃ (y : Seq H) (a : ∀ i, A i), image y = v ∧ (∀ i, y.val i = F i (a i)) ∧
      ∀ l, ∀ᶠ i in U, P l i (a i) := by
  choose x a hd hx hp using h
  have ht : Tendsto (fun m => image (x m)) atTop (𝓝 v) := by
    rw [Metric.tendsto_nhds]
    intro ε he
    filter_upwards [allowance_limit.eventually (gt_mem_nhds he)] with m hm using
      (hd m).trans_lt hm
  obtain ⟨k,y,hk,hy,he,hl⟩ := diagonal ht.cauchySeq
    (fun m i => ∀ l ≤ m, P l i (a m i)) hp
  refine ⟨y,fun i => a (k i) i,tendsto_nhds_unique hl ht,?_,?_⟩
  · exact fun i => (he i).trans (hx (k i) i)
  intro l
  filter_upwards [hy,hk.eventually (eventually_ge_atTop l)] with i hi hn using hi l hn

theorem approximation {P : ∀ i, H i → Prop} {v : Space H}
    (h : ∀ ε : ℝ, 0 < ε → ∃ x : Seq H, dist v (image x) < ε ∧ ∀ᶠ i in U, P i (x.val i)) :
    HasRep P v := by
  have he : v ∈ closure {y : Space H | HasRep P y} := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨x,hx,hp⟩ := h ε hε
    exact ⟨image x,⟨x,rfl,hp⟩,hx⟩
  rwa [(closed_reps P).closure_eq] at he

end Subthree.Ultra
