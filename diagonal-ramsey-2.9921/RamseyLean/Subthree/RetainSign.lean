import Subthree.RetainOrthogonality

/-! Countably many choices of constants also preserve the uniform sign and rectangle bounds. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Frob.Tensor

def SignAt (j : Bool) (L : Filter ℕ) :=
  ∀ A B D : ℝ, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ i in L, ∀ {I : Type} [Fintype I] {x z : R.Row i → Vec I}
      {f g : R.Row i → ℝ},
      Quad.Fit (R.rowWeights i) x (R.pwr i) A B →
      Quad.Fit (R.rowWeights i) z (R.pwr i) A B →
      (∀ w, f w ∈ Set.Icc 0 D) → (∀ w, g w ∈ Set.Icc 0 D) →
      -ε ≤ (R.pwr i : ℝ) * (R.rowWeights i).avg (fun a b =>
        f a * g b * (R.x i).X j a b * ⟪x a,z b⟫^2)

lemma keep_sign (j : Bool) : Retain (R.SignAt j) := by
  have hu := Retain.schedule fun m => R.square_sign j (m+1) (A := m+1) (D := m+1)
    (le_add_of_nonneg_left (Nat.cast_nonneg m)) (le_add_of_nonneg_left (Nat.cast_nonneg m))
    (allowance_pos m)
  apply hu.mono
  intro L hL A B D ε he
  obtain ⟨m,_,hb,hε⟩ := Retain.budget 0 (max (max A B) D) he
  obtain ⟨h₀,hd⟩ := max_le_iff.mp hb
  obtain ⟨ha,hb'⟩ := max_le_iff.mp h₀
  filter_upwards [hL m] with i hi I _ x z f g hx hz hf hg
  exact (neg_le_neg hε).trans (hi (x := x) (z := z) (f := f) (g := g)
    ⟨hx.power,fun w => (hx.length w).trans ha,hx.fourth.trans hb'⟩
    ⟨hz.power,fun w => (hz.length w).trans ha,hz.fourth.trans hb'⟩
    (fun w => ⟨(hf w).1,(hf w).2.trans hd⟩) (fun w => ⟨(hg w).1,(hg w).2.trans hd⟩))

variable {R}

def RectAt (D D' : RowOp R.Row R.pwr) (L : Filter ℕ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ i in L, ∀ u v : Finset (R.Row i),
    |∑ x ∈ u, ∑ y ∈ v, (R.rowWeights i).mass x * (R.rowWeights i).mass y *
      (R.kernel D i x y * R.kernel D' i x y)| ≤ ε

lemma KernelRect.keep {D D' : RowOp R.Row R.pwr} (h : KernelRect (R := R) D D') :
    Retain (RectAt (R := R) D D') :=
  Retain.accuracy h (fun _ _ _ hε hu s t => (hu s t).trans hε)

end Subthree.Run
