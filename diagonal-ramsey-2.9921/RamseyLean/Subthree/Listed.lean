import Subthree.Table
import Subthree.Continuum
import Subthree.Diagonal

/-! From the explicit finite list of price families to the proposed
diagonal theorem. Only their admissibility is used as an input. -/
noncomputable section
namespace Subthree
open Grid Overlaps Filter Real

def Listed {s : Setting} (P : Plan s) : Prop :=
  ∃ b ∈ Grid.Table.rows, ∃ o x y, b.uses o x y ∧ Linked o s ∧
    ∃ v : ℝ, 0 ≤ v ∧ v ≤ 1 ∧ Interpolates P x y v

theorem criterion_of_list (pay : ∀ {s : Setting} (P : Plan s), Listed P → P.Admissible) :
    Criterion := by
  intro i hi hi' d hd _
  obtain ⟨b,hb,rfl,ho⟩ := Grid.Table.lookup hi hi'
  refine cover_block b hi' ho ?_ hd
  intro o x y hh s P hs v hv hv' hv''
  exact pay P ⟨b,hb,o,x,y,hh,hs,v,hv,hv',hv''⟩

def Conclusion : Prop :=
  (limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp (2*0.547979446)) ∧
  exp (2*0.547979446) < 2.9921 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ r : ℕ, IsLeast {m : ℕ | ∀ G : SimpleGraph (Fin m),
          (∃ X, G.IsNClique n X) ∨ (∃ X, G.IsNIndepSet n X)} r ∧
        (r : ℝ) < (2.9921:ℝ)^n ∧ r < 3^n

theorem of_list (pay : ∀ {s : Setting} (P : Plan s), Listed P → P.Admissible) :
    Conclusion := by
  have h := criterion_of_list pay
  obtain ⟨N,hN⟩ := diagonal h
  exact ⟨root_bound h,base_change,N,fun n hn =>
    ⟨ramseyNumber n n,⟨ramsey_forces n n,fun _ hf => ramsey_le hf⟩,hN n hn⟩⟩

end Subthree
