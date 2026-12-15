import Subthree.PrefixFilter

/-! A prefix window and a mark event read at a later time give a single count from that later record. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {J : Type} [Fintype J]
open Labels
variable {a : Fin k → Mark s} {h : r ≤ s}

lemma Snapshot.countVia {s : ℕ} (A : Snapshot s) (U : Set (Mark s)) (K : Finset ℕ)
    (he : ∀ i : Fin A.size, i.val ∈ K ↔ A.tags i ∈ U)
    (hl : ∀ i ∈ K, i < A.size) : A.howMany U = K.card := by
  apply card_bij (fun i _ => i.val)
  · exact fun _ hi => (he _).mpr (mem_filter.mp hi).2
  · exact fun _ _ _ _ h => Fin.ext h
  intro k hk
  exact ⟨⟨k,hl k hk⟩,mem_filter.mpr ⟨mem_univ _,(he _).mp hk⟩,rfl⟩

lemma Paths.number_cut (D : Paths Ω) (h : r ≤ s) (T : Set (Mark s)) (ω : Ω) :
    D.number r (cut s ⁻¹' T) ω =
      ((D.data ω s).howMany {a | inside h a ∧ a ∈ T}:ℝ) := by
  unfold number
  apply congrArg Nat.cast
  symm
  have he (k : Fin (D.data ω s).size) :
      k.val ∈ D.members r (cut s ⁻¹' T) ω ↔
        inside h ((D.data ω s).tags k) ∧ (D.data ω s).tags k ∈ T := by
    rw [D.mem_members,Set.mem_inter_iff,← inside_iff h,Set.mem_preimage,
      D.cut_track,Snapshot.entry_val]
  apply Snapshot.countVia _ _ _ he
  intro k hk
  have hl := (D.mem_members r _ ω k).mp hk
  exact (D.visible_iff s k ω).mp (visible_mono h hl.1)

end Subthree.Frob.Prefix
