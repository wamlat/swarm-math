import Subthree.PivotMass

/-! The nonlinear part of one more tilted factor has vanishing mean square. -/
noncomputable section
namespace Subthree.Weighted
open Overlaps Real Filter Finset Ent Observe Frob.Coupling
open scoped Topology
namespace Pivot
variable {W V U : Type} [Fintype W] [Fintype V] [Fintype U]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {n r u δ c t D a b : ℝ} {k : ℕ} {w : V → ℝ}

def increment (ν : Weights V) (L : W → V → ℝ) (r t : ℝ)
    (x : Fin k → W) (j : W) :=
  action ν L (fun y => (tilt L r t x y - 1) * bump L r t j y)

omit [Fintype W] in
lemma increment_cons (ν : Weights V) (L : W → V → ℝ) (r t : ℝ)
    (x : Fin k → W) (v j i : W) :
    increment ν L r t (Observe.cons v x) j i =
      increment ν L r t x j i +
        action ν L (fun y => tilt L r t x y * bump L r t v y * bump L r t j y) i := by
  unfold increment action
  rw [← Weights.mean_add]
  apply congrArg ν.mean
  funext y
  simp only [tilt_cons]
  ring

theorem increment_error (h : Input μ ν L n r u δ c) (ht : |t| ≤ c/4) (k : ℕ) :
    (draws k μ).mean (fun x => μ.mean fun j => energy μ (increment ν L r t x j)) ≤
      accum (grow (twoCost u δ c t)) k / r := by
  apply list_estimate μ (fun _ x => μ.mean fun j => energy μ (increment ν L r t x j))
  · intro x
    simp [energy,increment,action,tilt,Weights.mean_const]
  intro d x
  let g := fun v j =>
    action ν L (fun y => tilt L r t x y * bump L r t v y * bump L r t j y)
  have he (v j : W) : increment ν L r t (Observe.cons v x) j =
      fun i => increment ν L r t x j i + g v j i :=
    funext (increment_cons ν L r t x v j)
  simp_rw [he]
  apply (μ.mean_mono (fun v => μ.mean_mono
    (fun j => energy_add μ (increment ν L r t x j) (g v j)))).trans
  simp only [Weights.mean_scale,Weights.mean_add,Weights.mean_const]
  exact mul_le_mul_of_nonneg_left
    (add_le_add_right (fresh_two h (tilt_abs h ht x) t) _) (by norm_num)

end Pivot
end Subthree.Weighted

