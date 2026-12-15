import Subthree.LoebLaw

/-! Every finite label of a sampled point has a unique eventual value. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
variable [Finite A] [Finite B]

lemma pick_exists (f : ℕ → A) : ∃ a, ∀ᶠ i in U, f i = a :=
  (Ultrafilter.eventually_exists_iff (P := fun a i => f i = a)).mp
    (Eventually.of_forall fun i => ⟨f i,rfl⟩)

def pick (f : ℕ → A) := Classical.choose (pick_exists f)

lemma pick_spec (f : ℕ → A) : ∀ᶠ i in U, f i = pick f :=
  Classical.choose_spec (pick_exists f)

lemma pick_eq {f : ℕ → A} {a : A} (h : ∀ᶠ i in U, f i = a) : pick f = a := by
  obtain ⟨_,h₁,h₂⟩ := ((pick_spec f).and h).exists
  exact h₁.symm.trans h₂

lemma pick_comp (f : ℕ → A) (g : A → B) : pick (fun i => g (f i)) = g (pick f) :=
  pick_eq ((pick_spec f).mono fun _ hi => congrArg g hi)

def label (f : ∀ i, W i → A) (x : Point W) := pick (fun i => f i (x.val i))

lemma label_spec (f : ∀ i, W i → A) (x : Point W) :
    ∀ᶠ i in U, f i (x.val i) = label f x := pick_spec _

lemma label_set (f : ∀ i, W i → A) (S : Set A) :
    label f ⁻¹' S = lift (fun i => f i ⁻¹' S) := by
  ext x
  constructor
  · intro hx
    exact (label_spec f x).mono fun i hi => by
      change f i (x.val i) ∈ S
      rw [hi]
      exact hx
  intro hx
  obtain ⟨i,hi,hj⟩ := ((label_spec f x).and ((mem _ _).mp hx)).exists
  change label f x ∈ S
  rw [← hi]
  exact hj

end Subthree.Frob.Loeb
