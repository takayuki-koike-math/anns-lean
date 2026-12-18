module

public import Oka.AnalyticSpaceBaseCurveExact
public import Oka.AnalyticSpaceBasePointFinite

/-! For a regular parameter on the source, comparison is mono. Its cokernel is precisely the next parameter-torsion space. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan BaseSquare TraceChange ComplexStalk StalkModule


namespace BaseChange
variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
variable [SecondCountableTopology Y] {B : Functions Y}
variable (c : Curve.Coordinate B)
variable {W X : AnalyticSpace}
variable {j : W ⟶ X} {g : W ⟶ pt} {f : X ⟶ ofReduced c.atlas} {k : pt ⟶ ofReduced c.atlas}
variable (sq : IsPullback j g f k)
variable (M : SheafOfModules.{0} X.R) (q : ℕ) (p : pt)
variable (h : ProperSupport f.base M) (m : M.IsFiniteType)
variable (r : Parameter.Regular f.lift M (c.parameter (k.base p)))

include h m r in
theorem curve_mono : Mono (change sq q M) :=
  (point_monic _ p).mpr (curve_injective c sq M q p h m r)

abbrev curveCokernel :=
  G pt.scalars ((image g q).obj ((pull j).obj M)) p ⧸ (curveMap c sq M q p).range

def cokernelEquiv (h : ProperSupport f.base M) (m : M.IsFiniteType)
    (r : Parameter.Regular f.lift M (c.parameter (k.base p))) :
    curveCokernel c sq M q p ≃ₗ[ℂ]
      (Curve.mult c ((image f (q+1)).obj M) (k.base p)).ker :=
  let t := curve_exact c sq M q p h m r
  (Submodule.quotEquivOfEq _ _ t.exact.linearMap_ker_eq.symm).trans
    ((obstruction c sq M q p h m r).quotKerEquivOfSurjective t.onto)

include h m r in
theorem curve_cokernel :
    Module.finrank ℂ (curveCokernel c sq M q p) =
      Curve.defect c ((image f (q+1)).obj M) (k.base p) :=
  (cokernelEquiv c sq M q p h m r).finrank_eq

include sq h r in
theorem curve_target (a : Coherent X.R M) :
    Module.finrank ℂ (G pt.scalars ((image g q).obj ((pull j).obj M)) p) =
      Curve.size c ((image f q).obj M) (k.base p) +
        Curve.defect c ((image f (q+1)).obj M) (k.base p) := by
  have := point_finite _ (coherent_image sq h a q).1 p
  exact (curve_exact c sq M q p h a.1 r).dimension.trans
    (congrArg (fun n => n + Curve.defect c ((image f (q+1)).obj M) (k.base p))
      (curve_source c (k := k) p ((image f q).obj M)))

include h m r in
theorem curve_iso :
    IsIso (change sq q M) ↔ Function.Injective (Curve.mult c ((image f (q+1)).obj M)
      (k.base p)) := by
  have b : IsIso (change sq q M) ↔ Function.Bijective (curveMap c sq M q p) := by
    have := curve_mono c sq M q p h m r
    constructor
    · intro i
      exact ⟨curve_injective c sq M q p h m r,(point_epic _ p).mp inferInstance⟩
    intro a
    have := (point_epic (change sq q M) p).mpr a.2
    exact isIso_of_mono_of_epi _
  rw [b,(curve_exact c sq M q p h m r).bijective_iff]
  exact Submodule.subsingleton_iff_eq_bot.trans LinearMap.ker_eq_bot
end BaseChange
end Oka.Grauert.AnalyticSpace
