import Subthree.RunProcessConstruction

/-! Replacing one coordinate of an independent sample preserves its law. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

lemma refresh (p : Weights A) (i : Fin d) (g : (Fin d → A) → ℝ) :
    (draws d p).mean g = (draws d p).mean
      (fun x => p.mean fun y => g (Function.update x i y)) := by
  let f (z : (Fin d → A) × A) := (Function.update z.1 i z.2, z.1 i)
  have hf : Function.Involutive f := by
    rintro ⟨x,y⟩
    simp [f]
  let H (z : (Fin d → A) × A) := (draws d p).mass z.1 * p.mass z.2 * g z.1
  have he := Equiv.sum_comp hf.toPerm H
  have hu (x : Fin d → A) (y : A) :
      (draws d p).mass (Function.update x i y) * p.mass (x i) =
        (draws d p).mass x * p.mass y := by
    change (∏ j, p.mass (Function.update x i y j)) * _ = (∏ j, p.mass (x j)) * _
    have ht : ∏ j ∈ univ.erase i, p.mass (Function.update x i y j) =
        ∏ j ∈ univ.erase i, p.mass (x j) :=
      prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [← mul_prod_erase _ _ (mem_univ i),← mul_prod_erase _ (fun j => p.mass (x j))
      (mem_univ i),ht,Function.update_self]
    ring
  change ∑ z, H (f z) = ∑ z, H z at he
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [H,f,hu] at he
  simp only [mul_assoc,← mul_sum,← sum_mul,p.total,one_mul] at he
  exact he.symm

end Subthree.Labels
