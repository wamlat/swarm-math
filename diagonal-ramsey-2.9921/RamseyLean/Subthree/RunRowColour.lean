import Subthree.CliqueDiffuse

/-! The induced coloring on retained rows has the same forbidden size and diffuse row weights. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open ES Observe


def rowColour (i : ℕ) : Colour (R.Row i) where
  edge v w := (R.x i).C.edge v.val w.val
  symm v w := (R.x i).C.symm v.val w.val

lemma row_bad (i : ℕ) : (R.rowColour i).Bad univ (R.x i).N (R.x i).N := by
  let x := R.x i
  have h (j : Bool) (hb : x.C.Avoid j x.W x.N) : (R.rowColour i).Avoid j univ x.N := by
    intro S _ hm
    have hs : S.image Subtype.val ⊆ x.W := by
      intro y hy
      obtain ⟨w,_,rfl⟩ := mem_image.mp hy
      exact x.witness.red (x.in_domains w).1
    rw [← card_image_of_injective S Subtype.val_injective]
    apply hb _ hs
    intro v hv w hw he
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
    exact hm v hv' w hw' fun hh => he (congrArg Subtype.val hh)
  exact ⟨h true x.witness.bad.1,h false x.witness.bad.2⟩

lemma row_atom (i : ℕ) (v : R.Row i) :
    (R.rowWeights i).mass v ≤ 2*exp (-R.c*(R.x i).N) := by
  obtain ⟨l,rfl⟩ := (R.x i).rows.surjective v
  rw [← R.shifts i]
  exact (R.x i).atom (fun _ _ _ => 0) l

end Subthree.Run
