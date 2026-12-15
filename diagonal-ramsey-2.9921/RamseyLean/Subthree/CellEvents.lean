import Subthree.GraphCellBound

/-! Internal row events. Null events are allowed so that finite partitions can use fixed labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
open Ultra Overlaps Tensor
namespace Cells
variable {W I J : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b c M : ℝ}

abbrev Event (W : ℕ → Type) := ∀ i, Set (W i)

def mark (E : Event W) (i : ℕ) (w : W i) : ℝ := if w ∈ E i then 1 else 0

omit [∀ i, Fintype (W i)] in
lemma mark_nn (E : Event W) (i : ℕ) (w : W i) : 0 ≤ mark E i w := by
  unfold mark
  split <;> norm_num

omit [∀ i, Fintype (W i)] in
lemma mark_le (E : Event W) (i : ℕ) (w : W i) : mark E i w ≤ 1 := by
  unfold mark
  split <;> norm_num

def indicator (E : Event W) : Mask W :=
  ⟨mark E,1,Eventually.of_forall fun i w => by
    rw [abs_of_nonneg (mark_nn E i w)]
    exact mark_le E i w⟩

def restrict (E : Event W) (f : Mask W) : Mask W where
  f i w := mark E i w * f.f i w
  bound := by
    obtain ⟨b,hb⟩ := f.bound
    refine ⟨b,?_⟩
    filter_upwards [hb] with i hi
    intro w
    rw [abs_mul,abs_of_nonneg (mark_nn _ _ _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (mark_le _ _ _)).trans (hi w)

def mean (μ : ∀ i, Weights (W i)) (f : Mask W) := limit fun i => (μ i).mean (f.f i)

lemma mean_lim (μ : ∀ i, Weights (W i)) (f : Mask W) :
    Tendsto (fun i => (μ i).mean (f.f i)) U (𝓝 (mean μ f)) := by
  apply Bounded.converges
  obtain ⟨b,hb⟩ := f.bound
  refine ⟨b,?_⟩
  filter_upwards [hb] with i hi
  exact abs_le.mpr ⟨((μ i).mean_const (-b)).symm.le.trans
    ((μ i).mean_mono fun w => (abs_le.mp (hi w)).1),
    (μ i).mean_le fun w => (abs_le.mp (hi w)).2⟩

def prob (μ : ∀ i, Weights (W i)) (E : Event W) := mean μ (indicator E)

lemma prob_lim (μ : ∀ i, Weights (W i)) (E : Event W) :
    Tendsto (fun i => (μ i).mean (mark E i)) U (𝓝 (prob μ E)) :=
  mean_lim μ (indicator E)

lemma prob_nn (μ : ∀ i, Weights (W i)) (E : Event W) : 0 ≤ prob μ E :=
  ge_of_tendsto' (prob_lim μ E) fun i => (μ i).mean_nonneg (mark_nn E i)

lemma prob_le (μ : ∀ i, Weights (W i)) (E : Event W) : prob μ E ≤ 1 :=
  le_of_tendsto' (prob_lim μ E) fun i => (μ i).mean_le (mark_le E i)


end Cells

end Subthree.Frob
