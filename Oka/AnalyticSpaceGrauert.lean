module

public import Oka.AnalyticSpaceLocal
public import Oka.ProperLinearBound

/-! Grauert's theorem on the category of analytic spaces, with a uniform local bound in terms of the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart
variable {W X Y Z : AnalyticSpace}

variable (f : X ⟶ Y) {M : SheafOfModules.{0} X.R}

/-- The direct image uses the given morphism of sheaves of rings. -/
abbrev image (q : ℕ) : SheafOfModules.{0} X.R ⥤ SheafOfModules.{0} Y.R :=
  (direct f.lift.σ).rightDerived q

theorem on_support (h : ProperSupport f.base M) (m : Coherent X.R M) (q : ℕ) :
    Coherent Y.R ((image f q).obj M) :=
  grauert_on_support f.lift X.atlas Y.atlas h m q

theorem grauert (h : IsProperMap f.base) (m : Coherent X.R M) (q : ℕ) :
    Coherent Y.R ((image f q).obj M) :=
  on_support f (properSupport_of_proper h M) m q

theorem structure_image (h : IsProperMap f.base) (q : ℕ) :
    Coherent Y.R ((image f q).obj (SheafOfModules.unit X.R)) :=
  grauert f h X.coherent q

theorem local_vanishing (h : ProperSupport f.base M) (p : Y) :
    ∃ (V : Opens Y) (n : ℕ), p ∈ V ∧ ∀ {L : SheafOfModules.{0} X.R},
      moduleSupport L ⊆ moduleSupport M → Coherent X.R L → ∀ q ≥ n,
        ZeroOn ((image f q).obj L) V :=
  grauert_support_vanishing f.lift X.atlas Y.atlas h p

theorem bound (h : IsProperMap f.base) (p : Y) :
    ∃ (V : Opens Y) (n : ℕ), p ∈ V ∧ ∀ {L : SheafOfModules.{0} X.R},
      Coherent X.R L → ∀ q ≥ n, ZeroOn ((image f q).obj L) V := by
  obtain ⟨U,N,hp,k⟩ := local_vanishing f (properSupport_of_proper h (SheafOfModules.unit X.R)) p
  refine ⟨U,N,hp,fun {L} m q hq => k ?_ m q hq⟩
  exact ProperBase.support_unit _
end Oka.Grauert.AnalyticSpace
