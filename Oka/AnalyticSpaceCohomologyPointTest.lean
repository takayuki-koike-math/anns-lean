module

public import Oka.AnalyticSpaceCohomologyVariation
public import Oka.AnalyticSpaceBasePoint

/-! For a flat family the degree-q comparison at points detects every analytic base change, even for nonreduced spaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule IdealFamily _root_.Oka.Grauert.Perfect


namespace Cohomology
variable {W X Y Z : AnalyticSpace}
variable (f : X ⟶ Y) (M : SheafOfModules.{0} X.R) (q : ℕ) (y : Y)
variable (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (l : ∀ x, FlatOver f.lift M X.scalars x)

abbrev pointMap := BaseChange.comparison f (pointIn y) q M

include h

theorem epic_iff : Epi (pointMap f M q y) ↔ Good f.lift q y X.scalars M :=
  BaseChange.point_epi (FibreProduct.canonical f (pointIn y)) h q

include m l

theorem test : IsIso (pointMap f M q y) ↔ Good f.lift q y X.scalars M :=
  BaseChange.point_iso (FibreProduct.canonical f (pointIn y)) h q m (fun x _ => l x)

theorem of_points (k : Z ⟶ Y) (a : ∀ z, Epi (pointMap f M q (k.base z))) :
    IsIso (BaseChange.comparison f k q M) :=
  BaseChange.base_change (FibreProduct.canonical f k) h m q
    (fun _ x _ => l x) (fun z => (epic_iff f M q _ h).mp (a z))

theorem universal :
    (∀ (Z : AnalyticSpace) (k : Z ⟶ Y), IsIso (BaseChange.comparison f k q M)) ↔
      ∀ p, Epi (pointMap f M q p) := by
  refine ⟨fun e p => ?_,fun a _ k => of_points f M q h m l k fun z => a _⟩
  have a : IsIso (pointMap f M q p) := e pt (pointIn p)
  infer_instance

theorem failure : AnalyticSubset Y.A {p | ¬ IsIso (pointMap f M q p)} := by
  simp only [test f M q _ h m l]
  exact TraceChange.failure f.lift q Y.scalars X.scalars X.atlas Y.atlas h m Y.coherent
    (RingHom.ext (reduce_constant Y)) l

theorem nearby (a : Epi (pointMap f M q y)) :
    ∃ V : Opens Y, y ∈ V ∧
      ∀ (Z : AnalyticSpace) (k : Z ⟶ Y), (∀ z, k.base z ∈ V) →
        IsIso (BaseChange.comparison f k q M) := by
  let V : Opens Y := ⟨{p | ¬ IsIso (pointMap f M q p)}ᶜ,(failure f M q h m l).closed.isOpen_compl⟩
  exact ⟨V,not_not.mpr ((test f M q y h m l).mpr ((epic_iff f M q y h).mp a)),fun _ k u =>
    of_points f M q h m l k fun z =>
      (epic_iff f M q _ h).mpr ((test f M q _ h m l).mp (not_not.mp (u z)))⟩
end Cohomology
end Oka.Grauert.AnalyticSpace
