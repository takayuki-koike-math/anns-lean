module

public import Oka.ForsterJetSpan
public import Oka.ForsterJetSurjective
public import Oka.ForsterTheorem

/-! Simultaneous generation of the full first jet spaces of a coherent module on a Stein space by n(d+1)+d global sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace First

theorem from_cover (C : FrameCover M n d) (H : IsStein X.A) (m : Coherent X.R M) :
    ∃ s : Fin (n * (d+1) + d) → Sec M ⊤, ∀ x : X,
      Submodule.span ℂ (Set.range (sectionJet x ∘ s)) = ⊤ := by
  obtain ⟨a,ha⟩ := C.jet_selection
  choose s hs using fun k => C.realize (a k)
  refine ⟨s,fun x => top_unique ?_⟩
  intro t _
  obtain ⟨u,rfl⟩ := onto H m x t
  obtain ⟨b,hb⟩ := C.lift u
  obtain ⟨i,hi⟩ := C.cover x
  have h := (C.F i).jet_span hi (fun k => (a k).val i) (b.val i)
    (ha i ((C.F i).center hi) b)
  simp only [hb i x hi,fun k => hs k i x hi] at h
  exact h

theorem generators (H : IsStein X.A) (m : Coherent X.R M)
    (D : ChartsLE X d) (N : BoundedBy M n) :
    ∃ s : Fin (n * (d+1) + d) → Sec M ⊤, ∀ x : X,
      Submodule.span ℂ (Set.range (sectionJet x ∘ s)) = ⊤ :=
  from_cover (Forster.cover H m D N).some H m

end First
end Oka.Grauert.Forster
