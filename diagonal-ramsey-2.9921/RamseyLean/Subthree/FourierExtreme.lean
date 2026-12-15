import Subthree.FourierVariation

/-! A sufficient sign criterion stated directly for the smoothed
integrals of finite arrays. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def Pattern (p : Form) (r q : Range) : Prop :=
  ∀ (n : ℕ) (x : ArrayV (n+4)), x ∈ allowed r (n+4) →
    ∀ y ∈ allowed q (n+4), Nonempty (Shape (fee p (damping n) (act x) (act y)) r.C)

variable {r q : Range} {p : Form}

theorem calculus (hr : r.C ≤ 1) (hq : q.C ≤ 1) (h : Pattern p r q) (k : Pattern p.flip q r) :
    Calculus r q (fun n => objective p (damping n)) (objective p 0) := by
  refine ⟨stable p hr hq,fun n => ⟨continuous_objective p hr hq (damping_pos n).le,?_⟩⟩
  intro x hx y hy
  refine ⟨⟨_,h n x hx y hy,variation p hr hq hx (control_act hy) (damping_pos _)⟩,
    ⟨_,k n y hy x hx,?_⟩⟩
  dsimp only
  rw [show objective p (damping n) (act x) =
    (fun b => objective p.flip (damping n) b (act x)) from funext (swap p _ _)]
  exact variation p.flip hq hr hy (control_act hx) (damping_pos _)

theorem spectral_floor {ν η : Measure ℝ} {d : Spectrum ν} {e : Spectrum η} {z : ℝ}
    (hr : r.C ≤ 1) (hq : q.C ≤ 1) (h : Pattern p r q) (k : Pattern p.flip q r)
    (hd : Valid r d) (he : Valid q e) (hf : Floor r q (objective p 0) z) :
    z < objective p 0 (spectral d) (spectral e) :=
  (calculus hr hq h k).lower hd he hf

end Kernel

end Subthree.Marginal.Extreme
