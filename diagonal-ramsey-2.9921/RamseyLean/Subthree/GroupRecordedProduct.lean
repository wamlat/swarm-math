import Subthree.GroupRecord

/-! The joint observation of the counts automatically represents the finite ordered sum with any multiplicities. -/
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

omit [StandardBorelSpace Ω] [Nonempty Ω] in
lemma selection_read (ht : Function.Injective t) (s : Fin d → J)
    (hc : ∀ a, Recorded R.μ Y (R.multiplicity S z tag a) (N a)) :
    Observed R.μ Y (R.localSelections S (fun j => kind z tag (t (s j))))
      (fun ω => factorialProduct s (fun j => N (t j) ω)) := by
  have hp : Measurable (fun ω => fun j => N (t j) ω) :=
    Measurable.of_eval fun j => (hc _).meas
  refine ⟨(measurable_of_countable (factorialProduct s)).comp hp,?_⟩
  filter_upwards [ae_all_iff.mpr fun j => (hc (t j)).exact_value] with x hx
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_all.mpr hx] with i hi
  rw [sampled,selection_eq R S z tag ht]
  exact congrArg (factorialProduct s) (funext fun j => (hi j).symm)

end Subthree.Frob.Lists
