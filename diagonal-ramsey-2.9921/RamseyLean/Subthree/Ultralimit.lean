import Subthree.GraphEstimates

/-! Choose a single nonprincipal ultrafilter on the graph indices.
All scalar limits and diagonal selections below use this filter. -/
noncomputable section
namespace Subthree.Ultra
open Real Filter Finset
open scoped Topology RealInnerProductSpace

abbrev U := (hyperfilter ℕ).toFilter

lemma large {p : ℕ → Prop} (h : ∀ᶠ i in atTop, p i) : ∀ᶠ i in U, p i :=
  h.filter_mono Nat.hyperfilter_le_atTop

theorem select (p : ℕ → ℕ → Prop) (h : ∀ m, ∀ᶠ i in U, p m i) :
    ∃ k : ℕ → ℕ, Tendsto k U atTop ∧ (∀ i, k i ≤ i) ∧ ∀ᶠ i in U, p (k i) i := by
  classical
  let k i := Nat.findGreatest (fun m => p m i) i
  refine ⟨k,?_,fun i => Nat.findGreatest_le _,?_⟩
  · rw [tendsto_atTop]
    intro m
    filter_upwards [h m,large (eventually_ge_atTop m)] with i hi hm
    exact Nat.le_findGreatest hm hi
  filter_upwards [h 0] with i hi
  exact Nat.findGreatest_spec (P := fun m => p m i) (Nat.zero_le i) hi

theorem simultaneous (p : ℕ → ℕ → Prop) (h : ∀ m, ∀ᶠ i in U, p m i) :
    ∃ k : ℕ → ℕ, Tendsto k U atTop ∧ ∀ᶠ i in U, ∀ m ≤ k i, p m i := by
  obtain ⟨k,hk,_,hp⟩ := select (fun l i => ∀ m ∈ range (l+1), p m i)
    (fun l => (eventually_all_finset _).mpr fun m _ => h m)
  refine ⟨k,hk,?_⟩
  filter_upwards [hp] with i hi
  exact fun m hm => hi m (mem_range.mpr (Nat.lt_succ_of_le hm))

def Bounded (f : ℕ → ℝ) := ∃ C : ℝ, ∀ᶠ i in U, |f i| ≤ C

def limit (f : ℕ → ℝ) := limUnder U f

lemma Bounded.converges {f : ℕ → ℝ} (h : Bounded f) : Tendsto f U (𝓝 (limit f)) := by
  obtain ⟨C,hC⟩ := h
  have hm : Set.Icc (-C) C ∈ (hyperfilter ℕ).map f := by
    apply Ultrafilter.mem_map.mpr
    exact hC.mono fun _ hi => abs_le.mp hi
  obtain ⟨x,_,hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  rw [Ultrafilter.coe_map] at hx
  exact tendsto_nhds_limUnder ⟨x,hx⟩

lemma of_limit {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f U (𝓝 x)) : Bounded f := by
  refine ⟨|x|+1,h.abs.eventually (ge_mem_nhds ?_)⟩
  linarith

lemma limit_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f U (𝓝 x)) : limit f = x :=
  h.limUnder_eq

lemma norm_limit {f : ℕ → ℝ} (h : Bounded f) : limit (fun i => |f i|) = |limit f| :=
  limit_eq h.converges.abs

lemma Bounded.add {f g : ℕ → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun i => f i + g i) := of_limit (hf.converges.add hg.converges)

lemma Bounded.mul {f g : ℕ → ℝ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (fun i => f i * g i) := of_limit (hf.converges.mul hg.converges)

lemma Bounded.mono {f g : ℕ → ℝ} (hf : Bounded f) (h : ∀ᶠ i in U, |g i| ≤ f i) :
    Bounded g := by
  obtain ⟨C,hC⟩ := hf
  refine ⟨C,?_⟩
  filter_upwards [hC,h] with i hi hg using hg.trans ((le_abs_self _).trans hi)

end Subthree.Ultra
