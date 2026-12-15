import Subthree.CellSign

/-! Successive limits first in the graph index and then in the refinement level. -/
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

abbrev successive : Filter (ℕ × ℕ) := atTop.curry U

theorem successive_iff {Y : Type*} [TopologicalSpace Y] [RegularSpace Y]
    {f : ℕ × ℕ → Y} {t : ℕ → Y} {a : Y}
    (ht : ∀ l, Tendsto (fun i => f (l,i)) U (𝓝 (t l))) :
    Tendsto f successive (𝓝 a) ↔ Tendsto t atTop (𝓝 a) := by
  constructor
  · intro h s hs
    obtain ⟨d,hd,hc,he⟩ := exists_mem_nhds_isClosed_subset hs
    exact (eventually_curry_iff.mp (h.eventually hd)).mono fun l hl =>
      he (hc.mem_of_tendsto (ht l) hl)
  intro h s hs
  obtain ⟨d,he,ho,ha⟩ := mem_nhds_iff.mp hs
  apply eventually_curry_iff.mpr
  filter_upwards [h.eventually (ho.mem_nhds ha)] with l hl
  exact (ht l).eventually (mem_of_superset (ho.mem_nhds hl) he)

lemma graph_index : Tendsto Prod.snd successive U := tendsto_snd.mono_left curry_le_prod

lemma squeeze_sq {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hg : Tendsto g l (𝓝 0)) (hf : ∀ᶠ i in l, f i ^ 2 ≤ g i) :
    Tendsto f l (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hu := hg.sqrt
  rw [Real.sqrt_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => abs_nonneg _) _
  filter_upwards [hf] with i hi
  exact (Real.sqrt_sq_eq_abs (f i)).symm.le.trans (Real.sqrt_le_sqrt hi)


end Cells

end Subthree.Frob
