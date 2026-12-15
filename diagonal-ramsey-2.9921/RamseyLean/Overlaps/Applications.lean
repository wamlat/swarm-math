module

public import Overlaps.AllPowers

/-! Standalone statements of the two averaging inequalities.
No scalar estimate is assumed in either theorem. -/

@[expose] public section
noncomputable section
namespace Overlaps
open Param Real

/-- The two-overlap inequality for arbitrary large positive integer powers. -/
theorem two_overlap_gain {C ε : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ n ≥ N, ∀ {ι : Type*} [Fintype ι] (μ : Weights ι)
      (X Y d e : ι → ι → ℝ) (E : ι → ι → Prop) [DecidableRel E],
      Gram X → Gram Y →
      (∀ i j, |d i j-1| ≤ κ) → (∀ i j, |e i j-1| ≤ κ) →
      μ.avg (fun i j => truncPower n (d i j*X i j) + truncPower n (e i j*Y i j)) ≤ C →
      μ.avg (fun i j => if E i j then 0 else 1) ≤ κ →
      1 - ε ≤ μ.avg (fun i j => if E i j then
        min (exp (psi h) * truncPower n (d i j*X i j) * truncPower n (t*(e i j*Y i j)))
          (exp (psi (t*h)) * truncPower n (t*(d i j*X i j)) * truncPower n (e i j*Y i j))
        else 0) := by
  obtain ⟨N, κ, hk, H⟩ := overlap_gain two hC hε
  refine ⟨N, κ, hk, ?_⟩
  intro n hn ι inst μ X Y d e E dec hx hy
  exact H n hn μ X Y d e E hx hy (fun _ _ => Set.mem_univ _)

/-- With one overlap the height u and tilt v can be any positive numbers. -/
theorem one_overlap_gain {u v C ε : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hC : 0 ≤ C) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ κ : ℝ, 0 < κ ∧ ∀ n ≥ N, ∀ {ι : Type*} [Fintype ι] (μ : Weights ι)
      (X d : ι → ι → ℝ) (E : ι → ι → Prop) [DecidableRel E],
      Gram X → (∀ i j, |d i j-1| ≤ κ) →
      μ.avg (fun i j => truncPower n (d i j*X i j)) ≤ C →
      μ.avg (fun i j => if E i j then 0 else 1) ≤ κ →
      1 - ε ≤ μ.avg (fun i j => if E i j then
        min (exp (psi u) * truncPower n (d i j*X i j))
          (exp (psi (v*u)) * truncPower n (v*(d i j*X i j))) else 0) := by
  obtain ⟨N, κ, hk, H⟩ := overlap_gain (single u v hu hv) (C := C+1) (by linarith) hε
  refine ⟨N, κ, hk, ?_⟩
  intro n hn ι inst μ X d E dec hx hd hc hb
  have hz : truncPower n 0 = 1 := by simp [truncPower]
  have hs := H n hn μ X (fun _ _ => 0) d (fun _ _ => 1) E hx Gram.zero
    (fun _ _ => rfl) hd (fun _ _ => by simpa using hk.le)
  simp only [mul_zero, hz, Weights.avg_add, Weights.avg_const,
    Profile.minGain, single, mul_one] at hs
  exact hs (by linarith) hb

end Overlaps
