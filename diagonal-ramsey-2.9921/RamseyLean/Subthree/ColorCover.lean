import Subthree.BlockColor

/-! No pairwise disjoint collection of proper blocks of one color can cover the slots. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open scoped Classical

variable {A : Type} [DecidableEq A]
  {B C S U V : Finset A} {P Q R : Finset (Finset A)}
  {a b : ℝ} {f g β γ : Finset A → ℝ}

variable {D : Finset A} {i j : A} {k : Bool}

lemma Fits.unique (h : Fits S R) (hb : B ∈ R) (hc : C ∈ R)
    (hi : i ∈ B) (hj : i ∈ C) : B = C := by
  by_contra he
  exact disjoint_left.mp (h.blocks hb hc he) hi hj

variable [Fintype A]

lemma first_not_cover (hd : j ∉ D) (h : Fits univ R) (hc : ∀ B ∈ R, color D i B = true) :
    covered R ≠ univ := by
  intro hu
  have hall (a : A) : ∃ B ∈ R, a ∈ B := mem_covered.mp (hu.symm ▸ mem_univ a)
  obtain ⟨B,hb,hj⟩ := hall j
  obtain ⟨hi,a,ha,hn⟩ := (color_first.mp (hc B hb)).resolve_left (fun hs => hd (hs hj))
  obtain ⟨C,he,hm⟩ := hall a
  exact hn ((h.unique he hb (first_contains (hc C he) hm ha) hi) ▸ hm)

lemma second_not_cover (hp : ∀ B ∈ R, B ≠ univ)
    (h : Fits univ R) (hc : ∀ B ∈ R, color D i B = false) :
    covered R ≠ univ := by
  intro hu
  have hall (a : A) : ∃ B ∈ R, a ∈ B := mem_covered.mp (hu.symm ▸ mem_univ a)
  obtain ⟨B,hb,hi⟩ := hall i
  apply hp B hb
  apply eq_univ_of_forall
  intro a
  obtain ⟨C,he,ha⟩ := hall a
  by_cases hx : C = B
  · exact hx ▸ ha
  · exfalso
    apply color_second.mp (hc C he)
    left
    intro j hj
    by_contra hd
    exact disjoint_left.mp (h.blocks he hb hx) hj (second_contains (hc B hb) hi hd)

lemma not_cover (hd : j ∉ D) (hp : ∀ B ∈ R, B ≠ univ)
    (h : Fits univ R) (hc : ∀ B ∈ R, color D i B = k) :
    covered R ≠ univ := by
  cases k
  · exact second_not_cover hp h hc
  · exact first_not_cover hd h hc

end Slots

end Subthree.Frob
