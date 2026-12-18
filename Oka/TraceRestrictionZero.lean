module

public import Oka.TraceRestrictionPoint

/-! Equality on degree-zero sections between actual restriction and the stalk comparison. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceRestriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase LerayBoundary
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable [T2Space X] (h : ProperSupport f M)

omit [T2Space X] in
theorem onSections (s : Sec M ⊤) :
    ProperBase.restrict σ p M (show p ∈ (⊤ : Opens Y) from trivial) ((Serre.topSec σ M).symm s) =
      CohomologyPull.onSections (CompactTrace.incl (Fiber f p)) (under M) s := by
  rw [CohomologyPull.trace]
  change CompactTrace.restrictTop (Fiber f p) (under M) ⊤ (Set.subset_univ _) (Serre.topSec σ M ((Serre.topSec σ M).symm s)) = _
  rw [AddEquiv.apply_symm_apply]

theorem zero (x : (under M).H 0) :
    SupportTrace.equiv σ c p M h 0 (atPoint σ c p M 0 x) = restrict f p M 0 x := by
  obtain ⟨s,rfl⟩ := (Serre.hzero M).surjective x
  rw [atPoint_apply]
  change SupportTrace.equiv σ c p M h 0 (germ c _ _ (Leray.edge σ M 0 (Serre.hzero M s))) = _
  rw [Leray.edge_zero,← morph_germ,SupportTrace.germ_formula,onSections]
  apply (CohomologyPull.sections (trace f p M)).injective
  rw [AddEquiv.apply_symm_apply,restrict,CohomologyPull.zero]
  change _ = CohomologyPull.onSections _ _ ((CohomologyPull.sections (under M))
    ((CohomologyPull.sections (under M)).symm s))
  rw [AddEquiv.apply_symm_apply]
end Oka.Grauert.TraceRestriction
