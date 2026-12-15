import Subthree.GroupMoments

/-! Index a word by any finite collection of multiplicities, including zero slots of a given class. -/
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
variable [Fintype J]

lemma slots_product (s : Fin d → J) (f : J → ℝ) :
    (∏ k, f (s k)) = ∏ j, f j ^ Fintype.card (Occurs s j) := by
  rw [← (Equiv.sigmaFiberEquiv s).prod_comp (fun k => f (s k)),Fintype.prod_sigma]
  refine prod_congr rfl fun j _ => ?_
  rw [← card_univ,← prod_const]
  exact prod_congr rfl fun i _ => congrArg f i.property

lemma slots_size (m : J → ℕ) (j : J) :
    Fintype.card {x : Σ a, Fin (m a) // x.1 = j} = m j := by
  let f : Fin (m j) → {x : Σ a, Fin (m a) // x.1 = j} := fun k => ⟨⟨j,k⟩,rfl⟩
  have he : Function.Bijective f := by
    constructor
    · intro k l h
      simpa [f] using h
    rintro ⟨⟨a,k⟩,ha⟩
    change a = j at ha
    subst a
    exact ⟨k,rfl⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f he),Fintype.card_fin]

theorem slots_exist (m : J → ℕ) :
    ∃ (d : ℕ) (s : Fin d → J), ∀ j, Fintype.card (Occurs s j) = m j := by
  let e := (Fintype.equivFin (Σ j, Fin (m j))).symm
  refine ⟨_,fun i => (e i).1,fun j => ?_⟩
  exact (Fintype.card_congr (Equiv.subtypeEquiv e (q := fun x => x.1 = j)
    (fun _ => Iff.rfl))).trans (slots_size m j)

end Subthree.Frob.Lists
