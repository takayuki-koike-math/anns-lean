module

public import Oka.TraceFamilyBound

/-! The long exact sequence of the inverse image on a fibre is linear over the base stalk. No properness is needed. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (q : ℕ)
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)

attribute [local instance] CompactTrace.left CompactTrace.right

include e in
theorem exact₂ :
    let _ := TraceGerm.moduleAt σ p C.X₁ q
    let _ := TraceGerm.moduleAt σ p C.X₂ q
    let _ := TraceGerm.moduleAt σ p C.X₃ q
    Function.Exact (TraceGerm.map σ p q C.f) (TraceGerm.map σ p q C.g) := by
  intro _ _ _ x
  have t := CompactTrace.module_exact e (Fiber f p)
  refine ⟨Sheaf.H.longSequence_exact₂ t x,?_⟩
  rintro ⟨y,rfl⟩
  exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
    ((Sheaf.H.longSequence_exact t q (q+1) rfl).zero 0)) y

theorem exact₃ :
    let _ := TraceGerm.moduleAt σ p C.X₂ q
    let _ := TraceGerm.moduleAt σ p C.X₃ q
    let _ := TraceGerm.moduleAt σ p C.X₁ (q+1)
    Function.Exact (TraceGerm.map σ p q C.g) (TraceGerm.delta σ p q e) :=
  fun x => fibreBoundary_exact f p e q x

theorem exact₁ :
    let _ := TraceGerm.moduleAt σ p C.X₃ q
    let _ := TraceGerm.moduleAt σ p C.X₁ (q+1)
    let _ := TraceGerm.moduleAt σ p C.X₂ (q+1)
    Function.Exact (TraceGerm.delta σ p q e) (TraceGerm.map σ p (q+1) C.f) := by
  intro _ _ _ x
  have t := CompactTrace.module_exact e (Fiber f p)
  refine ⟨fun h => Sheaf.H.longSequence_exact₁ t x h rfl,?_⟩
  rintro ⟨y,rfl⟩
  exact DFunLike.congr_fun (congrArg (fun m => AddCommGrpCat.Hom.hom m)
    ((Sheaf.H.longSequence_exact t q (q+1) rfl).zero 2)) y
end Oka.Grauert.TraceFamily
