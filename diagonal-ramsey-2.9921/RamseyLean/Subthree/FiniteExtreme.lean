import Subthree.VarianceCases

/-! An extremal principle on two finite arrays, with an arbitrary
number of entries on each side. No compactness assumption on the
space of probability laws is needed. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal


def First (F : Action → ℝ) (r : Range) {n : ℕ} (p : ArrayV n) :=
  ∃ T, Nonempty (Shape T r.C) ∧ Variation F r p T

def Regular (F : Action → Action → ℝ) (r s : Range) (n m : ℕ) :=
  ContinuousOn (fun x : ArrayV n × ArrayV m => F (act x.1) (act x.2))
    ((allowed r n) ×ˢ (allowed s m)) ∧
  ∀ p ∈ allowed r n, ∀ q ∈ allowed s m,
    First (fun a => F a (act q)) r p ∧ First (F (act p)) s q

variable {F : Action → Action → ℝ} {r s : Range} {n m : ℕ} {p : ArrayV n} {q : ArrayV m}

theorem First.reduced {G : Action → ℝ} (hf : First G r p)
    (hm : IsMinOn (fun b => G (act b)) (allowed r n) p) (hp : p ∈ allowed r n)
    (hn : 4 ≤ n) : Reduced r (act p) := by
  obtain ⟨T,⟨h⟩,hd⟩ := hf
  exact (variation_stationary hd hm).reduced hp h hn

theorem finite_extreme (h : Regular F r s n m) (hn : 4 ≤ n) (hm : 4 ≤ m)
    (hp : p ∈ allowed r n) (hq : q ∈ allowed s m) :
    ∃ a b, Reduced r a ∧ Reduced s b ∧ F a b ≤ F (act p) (act q) := by
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,hz⟩ := ((compact r n).prod (compact s m)).exists_isMinOn
    ⟨(p,q),hp,hq⟩ h.1
  obtain ⟨h₁,h₂⟩ := h.2 u hu v hv
  have ha : IsMinOn (fun x => F (act x) (act v)) (allowed r n) u :=
    fun x hx => hz (show (x,v) ∈ allowed r n ×ˢ allowed s m from ⟨hx,hv⟩)
  have hb : IsMinOn (fun y => F (act u) (act y)) (allowed s m) v :=
    fun y hy => hz (show (u,y) ∈ allowed r n ×ˢ allowed s m from ⟨hu,hy⟩)
  exact ⟨_,_,h₁.reduced ha hu hn,h₂.reduced hb hv hm,
    hz (show (p,q) ∈ allowed r n ×ˢ allowed s m from ⟨hp,hq⟩)⟩

end Subthree.Marginal.Extreme
