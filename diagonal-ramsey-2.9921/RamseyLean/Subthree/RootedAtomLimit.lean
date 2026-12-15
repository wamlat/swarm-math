import Subthree.RootedAtoms

/-! The integral of the limiting moment on each label pair is the limit of the actual masked graph moment. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]
variable {K : ℕ → Type} [∀ i, Fintype (K i)] {W : ℕ → Type} [∀ i, Fintype (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)} {y : ∀ i, W i → Vec (J i)}
open Cells
variable {P Q L : Level W} {t : Q.Label → P.Label} {a b c d M N ε : ℝ}
variable {H F G : Table W}
open MeasureTheory
open scoped ENNReal
variable {Z : Type} [MeasurableSpace Z] {ρ : Measure Z}
  {F₁ F₂ : ℕ → Z → ℝ} {p : ℕ → Level W}
variable (D : Trajectory μ p ρ)
variable (X Y : Side μ I A)

theorem atom_moment [IsFiniteMeasure ρ] (hf : FastTable μ p (momentCell X Y))
    (n : ℕ) (a b : (p n).Label) :
    (∫ z in D.atom n a b, D.atLimit (momentCell X Y) z ∂ρ) =
      ⟪X.mass ((p n).event a),Y.mass ((p n).event b)⟫ := by
  apply tendsto_nhds_unique ((D.dominated (moment_regular X Y) hf).on_event (D.atom n a b))
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop n] with m hm
  obtain ⟨t,ht⟩ := (show (p m).Finer (p n) from D.nested hm)
  rw [D.atom_integral _ hm,moment_visible _ _ _ _ _ (visible_event ht a) (visible_event ht b)]

theorem actual_atom [IsFiniteMeasure ρ] (hf : FastTable μ p (momentCell X Y))
    (n : ℕ) (a b : (p n).Label) :
    Tendsto (actual X Y ((p n).event a) ((p n).event b)) U
      (𝓝 (∫ z in D.atom n a b, D.atLimit (momentCell X Y) z ∂ρ)) := by
  rw [atom_moment D X Y hf]
  exact actual_lim _ _ _ _

end Subthree.Frob.Tensor.Rooted
