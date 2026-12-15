import Subthree.LoebVanishing

/-! Diffuseness of one side forces zero conditional mean on every good pair of types. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Tensor.Rooted
variable {p : ℕ → Level W} {n m : ℕ}
open ProbabilityTheory
variable [∀ i, Fintype (W i)] [∀ i, Nonempty (W i)] {μ : ∀ i, Weights (W i)}
  {Ω : Type} [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]
  {Y : Point (Pair W) → Ω} {f : Ω → ℝ}
open scoped RealInnerProductSpace
variable {ι κ : Type} [Countable ι] [Countable κ]
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {J : Type}
  {X Z : Side μ I J} [Fintype A] [DecidableEq A]
variable {H : J → Ω → ℝ}
variable {hp : Monotone p} {z : Types p}

open Tensor

omit [∀ i, Nonempty (W i)] in
lemma diffuse_cell (X Z : Side μ I J) (j : J) (hd : Diffuse μ (component X.X j))
    (P : Level W) (a b : P.Label) :
    momentCell (X.take fun _ : Unit => j) (Z.take fun _ : Unit => j) P a b = 0 := by
  have he : (X.take fun _ : Unit => j).mass (P.event a) = 0 :=
    hd.mass_zero (X.moments j) (Fintype.card_unit) (Cells.indicator (P.event a))
  have hv : (X.take fun _ : Unit => j).value P a = 0 := by
    change (prob μ (P.event a))⁻¹ • (X.take fun _ : Unit => j).mass (P.event a) = 0
    rw [he,smul_zero]
  rw [momentCell,hv,inner_zero_left]

theorem Good.centered (h : Good X Z hp Y H z) (j : J) (hd : Diffuse μ (component X.X j)) :
    Integrable (H j) (kernel μ p Y z) ∧ (∫ ω, H j ω ∂kernel μ p Y z) = 0 := by
  obtain ⟨hi,hm⟩ := h.moment (fun _ : Unit => j)
  rw [(path μ hp).limit_zero (diffuse_cell X Z j hd)] at hm
  have he : monomial H (fun _ : Unit => j) = H j := by funext ω; simp [monomial]
  rw [he] at hi hm
  exact ⟨hi,hm⟩

end Subthree.Frob.Loeb
