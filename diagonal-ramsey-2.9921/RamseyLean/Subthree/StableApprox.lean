import Subthree.StableSpace

/-! Access to the closed subspace by uniform finite approximations.
The bound may depend on the requested accuracy. -/
noncomputable section
namespace Subthree.Ultra
open Filter

lemma witnesses {A : ℕ → Type} [∀ i, Nonempty (A i)] {p : ∀ i, A i → Prop}
    (h : ∀ᶠ i in U, ∃ a, p i a) : ∃ a : ∀ i, A i, ∀ᶠ i in U, p i (a i) := by
  classical
  let f (i : ℕ) := if hi : ∃ a, p i a then hi.choose else Classical.arbitrary (A i)
  refine ⟨f,?_⟩
  filter_upwards [h] with i hi
  simpa only [f,dite_eq_left hi] using hi.choose_spec

end Subthree.Ultra
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

def Approximable (n : ℕ → ℕ) (T : ∀ i, Mats I J i) :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 ≤ c ∧
    ∀ᶠ i in U, ∃ A : Mats I J i, Op A (c/(n i:ℝ)) ∧ ‖T i - A‖ ≤ ε

theorem stable_iff (x : Seq (Mats I J)) :
    image x ∈ stable n I J ↔ Approximable n x.val := by
  change image x ∈ closure (ops n I J : Set (Space (Mats I J))) ↔ _
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨_,⟨c,hc,y,rfl,hy⟩,hd⟩ := h ε he
    refine ⟨c,hc,?_⟩
    filter_upwards [hy,(image_dist x y).eventually (ge_mem_nhds hd)] with i hi ht
    exact ⟨y.val i,hi,by rwa [← dist_eq_norm]⟩
  intro h ε he
  have ht : 0 < ε/2 := half_pos he
  obtain ⟨c,hc,h⟩ := h _ ht
  obtain ⟨Y,hY⟩ := witnesses h
  obtain ⟨C,hC⟩ := x.controlled.bound
  have hb : Controlled Y := by
    apply Controlled.of_bound (C := ε/2+C)
    filter_upwards [hY,hC] with i hi hci
    rw [← dist_zero_right]
    apply (dist_triangle _ (x.val i) _).trans
    rw [dist_comm,dist_eq_norm,dist_zero_right]
    exact add_le_add hi.2 hci
  let y := Ultra.Seq.mk Y hb
  refine ⟨image y,⟨c,hc,y,rfl,hY.mono (fun _ hi => hi.1)⟩,?_⟩
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply le_of_tendsto (image_dist x y)
  filter_upwards [hY] with i hi
  rw [dist_eq_norm]
  exact hi.2

theorem fixed_iff (x : Seq (Mats I J)) :
    project n (image x) = image x ↔ Approximable n x.val := by
  rw [project_fixed,stable_iff]

end Subthree.Frob
