module

public import Oka.TraceRestrictionComparison

/-! The canonical inverse-image restriction is complex-linear. The formula for the previous, unnormalized edge includes its cumulative sign. -/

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

def linear (q : ℕ) :
    let _ := Serre.complexModule ((pull σ ⊤).comp c) M q
    let _ := TraceGerm.complex σ c p M q
    (under M).H q →ₗ[ℂ] target f p M q :=
  CohomologyPull.linear (CompactTrace.incl (Fiber f p)) ((pull σ ⊤).comp c) M q

variable [T2Space X] (h : ProperSupport f M)

theorem linear_eq (q : ℕ) :
    let _ := Serre.complexModule ((pull σ ⊤).comp c) M q
    let _ := TraceGerm.complex σ c p M q
    linear σ c p M q =
      (TraceGerm.complexLinear σ c p M q h).toLinearMap.comp (atPoint σ c p M q) := by
  let _ := Serre.complexModule ((pull σ ⊤).comp c) M q
  let _ := TraceGerm.complex σ c p M q
  exact LinearMap.ext fun x => (comparison σ c p M h q x).symm

theorem original (q : ℕ) (x : (under M).H q) :
    SupportTrace.equiv σ c p M h q
      (germ c (im σ M q) (show p ∈ (⊤ : Opens Y) from trivial) (Leray.edge σ M q x)) =
        normalize q (restrict f p M q x) := by
  let _ := Serre.sectionsModule c (im σ M q)
  let v := (SupportTrace.equiv σ c p M h q).toAddMonoidHom.comp
    (globalMap c p (im σ M q)).toAddMonoidHom
  rw [← comparison σ c p M h,atPoint_apply,edge_apply]
  change v (Leray.edge σ M q x) = normalize q (v (normalize q (Leray.edge σ M q x)))
  rw [normalize_map,normalize_sq]
end Oka.Grauert.TraceRestriction
