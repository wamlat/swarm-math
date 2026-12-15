import Subthree.GroupFactorials

/-! All vectors of nonnegative integer orders are covered simultaneously on almost every fibre. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable {i r : ℕ} {w : Loeb.Pair W i} {A J : Type}
  {z : ∀ i, L i ↪ ℕ} {tag : ∀ i, Finset (L i) → A}
open Loeb Tensor.Rooted
variable [∀ i, Nonempty (W i)]
  {p : ℕ → Level W} {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {N : A → Ω → ℕ} [Fintype J] {t : J → A}
variable [∀ i, DecidableEq (L i)] [∀ i, DecidableEq (W i)]

theorem group_moments (hu : R.Binary) (hv : S.Binary) (h : S.μ = R.μ)
    (hn : Tendsto n U atTop) (hm : Monotone p) (hy : AEMeasurable Y (pairLaw R.μ))
    (hr : ∀ a, TestReady R S (kind z tag a) p)
    (hc : ∀ a, Recorded R.μ Y (R.multiplicity S z tag a) (N a))
    (ht : Function.Injective t) :
    ∀ᵐ x ∂typesLaw R.μ p, Poisson.factorials (kernel R.μ p Y x) (fun j => N (t j)) := by
  unfold Poisson.factorials
  apply ae_all_iff.mpr
  intro m
  obtain ⟨d,s,hs⟩ := slots_exist m
  filter_upwards [factorial_moments hu hv h hn hm hy hr hc ht s] with x hx
  have he := slots_product s (fun j => ∫ ω, (N (t j) ω:ℝ) ∂kernel R.μ p Y x)
  simp only [factorialProduct,hs,he] at hx
  exact hx

end Subthree.Frob.Lists
