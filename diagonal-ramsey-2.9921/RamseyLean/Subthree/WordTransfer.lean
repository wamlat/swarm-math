import Subthree.WordForecast

/-! Graph variables at vanishing mean squared distance have the same limit on the paired row space. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {K H : ∀ i, W i → ℝ} {f g : Point W → ℝ}

theorem Converges.eq_of_error (hf : Converges μ K f) (hg : Converges μ H g)
    (he : Tendsto (fun i => (μ i).mean (fun x => (K i x - H i x)^2)) U (𝓝 0)) :
    f =ᵐ[law μ] g := by
  have ht := approx_read (summable_geometric_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)) hf (fun _ : ℕ => hg)
    (fun m => he.eventually (ge_mem_nhds (by positivity)))
  exact ht.mono fun _ hx => tendsto_nhds_unique hx tendsto_const_nhds

theorem Converges.transfer (hf : Converges μ K f) (hs : Square μ H)
    (he : Tendsto (fun i => (μ i).mean (fun x => (K i x - H i x)^2)) U (𝓝 0)) :
    Converges μ H f := by
  filter_upwards [hs.converges,hf.eq_of_error hs.converges he] with x hx hg
  rwa [hg]

end Subthree.Frob.Loeb
