module

public import Oka.ForsterSpanning

/-! Global generation by n + d sections once bounded coefficient lifts on a countable cover are available. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

theorem FrameCover.generators (C : FrameCover M n d)
    (H : IsStein X.A) (m : Coherent X.R M) :
    ∃ s : Fin (n+d) → Sec M ⊤, Thickening.Generates M s := by
  obtain ⟨a,ha⟩ := C.full
  choose s hs using fun k => C.realize (a k)
  refine ⟨s,generates_of_germs X.scalars ?_⟩
  intro x _
  let _ := StalkModule.structureAt X.scalars M x
  refine global_span H m x s ?_
  dsimp only
  intro u
  obtain ⟨i,hi⟩ := C.cover x
  obtain ⟨b,hb⟩ := C.lifts i u
  have e (k : Fin (n+d)) : atGerm (s k) x =
      combine X.scalars (C.F i).s trivial ((C.F i).matrix hi ((a k).val i)) :=
    (hs k i x hi).symm.trans ((C.F i).formula _ _)
  simp only [e,← hb hi,(C.F i).formula]
  exact full_range _ (ha i x hi) _ _
end Oka.Grauert.Forster
