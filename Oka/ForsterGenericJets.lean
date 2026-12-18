module

public import Oka.ForsterJetTheorem

/-! First-jet spanning is residual in the parameter space and descends to any represented sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace FrameCover
variable (C : FrameCover M n d)

def JetSpanning {K : Type} (a : K → C.Parameters) : Prop :=
  ∀ (i : C.T) (z : (C.F i).D) (b : C.Parameters), (C.F i).jetMap z (b.val i) ∈
    Submodule.span ℂ (Set.range fun k => (C.F i).jetMap z ((a k).val i))

theorem generic_jets :
    ∀ᶠ a : Fin (n * (d+1) + d) → C.Parameters in residual _, C.JetSpanning a := by
  have h (i : C.T) (r : Fin (C.F i).length) := (C.jetTest i r).generic
    ((C.F i).D.isOpen.prod isOpen_univ) (C.jet_bound i r)
  filter_upwards [eventually_countable_forall.mpr
    (fun i => eventually_countable_forall.mpr (h i))] with a ha
  intro i z b
  apply span_of_tests
  intro r v hv
  exact ha i r (z.val,v) ⟨z.property,trivial⟩ ⟨b,hv⟩

theorem global_jets (H : IsStein X.A) (m : Coherent X.R M)
    {K : Type} [Fintype K] {a : K → C.Parameters} {s : K → Sec M ⊤}
    (ha : C.JetSpanning a) (hs : ∀ k, C.Represents (a k).val (s k)) (x : X) :
    Submodule.span ℂ (Set.range (First.sectionJet x ∘ s)) = ⊤ := by
  apply top_unique
  intro t _
  obtain ⟨u,rfl⟩ := First.onto H m x t
  obtain ⟨b,hb⟩ := C.lift u
  obtain ⟨i,hi⟩ := C.cover x
  have h := (C.F i).jet_span hi (fun k => (a k).val i) (b.val i)
    (ha i ((C.F i).center hi) b)
  simp only [hb i x hi,fun k => hs k i x hi] at h
  exact h

end FrameCover
end Oka.Grauert.Forster
