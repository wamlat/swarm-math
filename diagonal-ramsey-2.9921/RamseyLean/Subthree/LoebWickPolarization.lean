import Subthree.LoebScalarFourth

/-! Polarization of second and fourth moments for two square-integrable observables with fourth moments. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {X : Ω → ℝ} {a b t x V : ℝ} {c : ℕ → ℝ}
variable [IsProbabilityMeasure ν] {F : ℕ → Ω → ℝ} {q : ℝ}
variable {Y : Ω → ℝ} {H : J → Ω → ℝ}

omit [IsProbabilityMeasure ν] in
lemma second_pm (hx : MemLp X 2 ν) (hy : MemLp Y 2 ν) :
    second ν (X + Y) = second ν X + second ν Y + 2*(∫ ω, X ω * Y ω ∂ν) ∧
    second ν (X - Y) = second ν X + second ν Y - 2*(∫ ω, X ω * Y ω ∂ν) := by
  have hi : Integrable (fun ω => X ω ^ 2 + Y ω ^ 2) ν :=
    hx.integrable_sq.add hy.integrable_sq
  have hc : Integrable (fun ω => 2 * (X ω * Y ω)) ν := (hx.integrable_mul hy).const_mul _
  have hp (ω) : (X ω + Y ω) ^ 2 = X ω ^ 2 + Y ω ^ 2 + 2 * (X ω * Y ω) := by ring
  have hn (ω) : (X ω - Y ω) ^ 2 = X ω ^ 2 + Y ω ^ 2 - 2 * (X ω * Y ω) := by ring
  simp only [second,Pi.add_apply,Pi.sub_apply,hp,hn,integral_add hi hc,integral_sub hi hc,
    integral_const_mul,integral_add hx.integrable_sq hy.integrable_sq,and_self]

omit [IsProbabilityMeasure ν] in
lemma fourth_int (hx : MemLp (fun ω => X ω ^ 2) 2 ν) :
    Integrable (fun ω => X ω ^ 4) ν := by
  simpa only [← pow_mul] using hx.integrable_sq

omit [IsProbabilityMeasure ν] in
lemma fourth_pm (hx : MemLp (fun ω => X ω ^ 2) 2 ν)
    (hy : MemLp (fun ω => Y ω ^ 2) 2 ν)
    (hp : MemLp (fun ω => (X+Y) ω ^ 2) 2 ν)
    (hn : MemLp (fun ω => (X-Y) ω ^ 2) 2 ν) :
    (∫ ω, (X+Y) ω ^ 4 ∂ν) + (∫ ω, (X-Y) ω ^ 4 ∂ν) =
      2*((∫ ω, X ω ^ 4 ∂ν) + (∫ ω, Y ω ^ 4 ∂ν)) + 12 * ∫ ω, X ω^2 * Y ω^2 ∂ν := by
  have hi : Integrable (fun ω => X ω ^ 4 + Y ω ^ 4) ν := (fourth_int hx).add (fourth_int hy)
  have hc : Integrable (fun ω => X ω^2 * Y ω^2) ν := hx.integrable_mul hy
  rw [← integral_add (fourth_int hp) (fourth_int hn),
    ← integral_add (fourth_int hx) (fourth_int hy),← integral_const_mul,← integral_const_mul,
    ← integral_add (hi.const_mul _) (hc.const_mul _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simp only [Pi.add_apply,Pi.sub_apply]; ring

end Subthree.Frob.Loeb
