module

public import Oka.AnalyticJetLength
public import Mathlib.Order.WellFoundedSet

/-! The ultrafilter limit of downward closed diagrams contains almost all of them by Dickson's lemma. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.HilbertSamuel
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 240000


variable {α ι : Type} [PartialOrder α] [WellQuasiOrderedLE α]

theorem finite_obstruction (A : Set α) :
    ∃ F : Set α, F.Finite ∧ F ⊆ A ∧ ∀ a ∈ A, ∃ b ∈ F, b ≤ a := by
  let F := {a | Minimal (fun x => x ∈ A) a}
  have t : IsAntichain (· ≤ ·) F := by
    intro a ha b hb i l
    exact i (le_antisymm l (hb.2 ha.1 l))
  refine ⟨F,WellQuasiOrderedLE.finite_of_isAntichain t,fun _ h => h.1,?_⟩
  intro a ha
  obtain ⟨b,l,h⟩ := (isPWO_of_wellQuasiOrderedLE A).exists_le_minimal ha
  exact ⟨b,h,l⟩

def limitSet (U : Ultrafilter ι) (A : ι → Set α) :=
  {a | ∀ᶠ i in (U : Filter ι), a ∈ A i}

theorem limit_contains (U : Ultrafilter ι) (A : ι → Set α) (h : ∀ i, IsLowerSet (A i)) :
    ∀ᶠ i in (U : Filter ι), A i ⊆ limitSet U A := by
  obtain ⟨F,f,b,g⟩ := finite_obstruction (limitSet U A)ᶜ
  have e : ∀ᶠ i in (U : Filter ι), ∀ a ∈ F, a ∉ A i :=
    f.eventually_all.mpr fun a t => Ultrafilter.eventually_not.mpr (b t)
  filter_upwards [e] with i j a t
  by_contra v
  obtain ⟨c,w,l⟩ := g a v
  exact j c w (h i l t)
end Oka.Grauert.HilbertSamuel
