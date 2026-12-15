import Subthree.ClusterProjected

/-! Any fixed number of dominated copies on each side supports conditional factorization with the original separation rule. -/
noncomputable section
namespace Subthree.Frob.Lists
open Overlaps Real Filter Finset Observe Ultra Weighted Labels
open scoped Topology Classical
variable {W L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (L i)]
  {n : ℕ → ℕ} {d : ℕ} {R : Lists W L n}
open Cells MeasureTheory
variable {S : Lists W L n}
variable {A : Type} [Fintype A] [Nonempty A] [∀ i, DecidableEq (L i)]

def copies (R : Lists W L n) (b : ∀ i, W i → L i × A → ℝ)
    (h : ∀ᶠ i in U, ∀ x t, 0 ≤ b i x t ∧ b i x t ≤ R.f i x t.1) :
    Lists W (fun i => L i × A) n where
  μ := R.μ
  f := b
  k := Fintype.card A * R.k
  C := Fintype.card A * R.C
  valid := (R.valid.and h).mono fun _ hi => hi.1.copies hi.2

theorem Relation.pull {G : ∀ i, L i → L i → Prop} (hg : Relation R S G)
    {a b : ∀ i, W i → L i × A → ℝ}
    (ha : ∀ᶠ i in U, ∀ x t, 0 ≤ a i x t ∧ a i x t ≤ R.f i x t.1)
    (hb : ∀ᶠ i in U, ∀ x t, 0 ≤ b i x t ∧ b i x t ≤ S.f i x t.1) :
    Relation (R.copies a ha) (S.copies b hb) (fun i => pullPairs A (G i)) := by
  obtain ⟨H,hh⟩ := hg.size
  refine ⟨⟨(Fintype.card A:ℝ)^2 * H,?_⟩,
    (hg.left.and ha).mono fun _ hi => hi.1.pull hi.2,
    (hg.right.and hb).mono fun _ hi => hi.1.pull hi.2⟩
  filter_upwards [hh] with i hi
  rw [holes_pull,mul_assoc]
  exact mul_le_mul_of_nonneg_left hi (sq_nonneg _)

end Subthree.Frob.Lists
