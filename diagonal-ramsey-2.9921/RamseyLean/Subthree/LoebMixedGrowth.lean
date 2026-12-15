import Subthree.BiasStages

/-! Two growth exponents on the joined family of stage counts and Gaussian entries. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ} {g : Types p → ℝ}
variable {I L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (L i)] {J K : Type}
  {X Z : Side μ I J} {C D : Side μ L K} {H : J → Ω → ℝ} {T : K → Ω → ℝ}

omit [∀ i, Nonempty (W i)] in
lemma mixed_growth (hc : ∀ k, Growth μ (component C.X k) 2)
    (hx : ∀ j, Growth μ (component X.X j) 1) (k : K ⊕ J) :
    Growth μ (component (joinSide C X).X k) (if Bias.kind k = false then 1 else 2) := by
  cases k with
  | inl k => simpa only [Growth,joinSide,joined_left,Bias.kind,Sum.elim_inl,
      Bool.true_eq_false,ite_false] using hc k
  | inr j => simpa only [Growth,joinSide,joined_right,Bias.kind,Sum.elim_inr,ite_true] using hx j

theorem Good.thin {hp : Monotone p} {z : Types p}
    (h : Good (joinSide C X) (joinSide D Z) hp Y (Sum.elim T H) z)
    (hc : ∀ k, Growth μ (component C.X k) 2)
    (hx : ∀ j, Growth μ (component X.X j) 1) :
    Bias.Thin (kernel μ p Y z) (Sum.elim T H) Bias.kind where
  toMomentLaw := h.law
  higher := by
    intro A _ _ s hs
    rw [Bias.mult,Fintype.card_subtype] at hs
    apply h.three s hs
    intro a
    simp only [mem_filter,mem_univ,true_and,Function.comp_apply]
    exact mixed_growth hc hx (s a)

end Subthree.Frob.Loeb
