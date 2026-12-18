module

public import Oka.TraceGermLinear

/-! Compatibility with the usual pullback of global functions, the complex action and restriction of scalars. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}
variable (q : ℕ)

open scoped ClosedSupport

abbrev upstairs (f : TopCat.of X ⟶ TopCat.of Y) (p : Y) (M : SheafOfModules.{0} R)
    (q : ℕ) : Module (Coeff R ⊤) (target f p M q) :=
  ClosedSupport.scalarAction (ClosedSupport.inverseImage (CompactTrace.incl (Fiber f p))) M q

abbrev complex : Module ℂ (target f p M q) :=
  ClosedSupport.complex (CompactTrace.incl (Fiber f p)) ((pull σ ⊤).comp c) M q

theorem global_smul (a : Coeff S ⊤) (x : target f p M q) :
    let _ := moduleAt σ p M q
    let _ := TraceGerm.upstairs f p M q
    StalkRing.global S p a • x = (show Coeff R ⊤ from pull σ ⊤ a) • x :=
  congrArg (fun v => Sheaf.H.map v q x) (scalar_global σ p M a)

theorem constant (a : ℂ) (x : target f p M q) :
    let _ := moduleAt σ p M q
    let _ := complex σ c p M q
    StalkModule.constants c p a • x = a • x :=
  global_smul σ p M q (c a) x

abbrev tower :
    let _ := Module.compHom (StalkRing.stalk S p) (StalkModule.constants c p)
    let _ := moduleAt σ p M q
    let _ := complex σ c p M q
    IsScalarTower ℂ (StalkRing.stalk S p) (target f p M q) := by
  let _ := Module.compHom (StalkRing.stalk S p) (StalkModule.constants c p)
  let _ := moduleAt σ p M q
  let _ := complex σ c p M q
  exact ⟨fun z b x => by
    change (StalkModule.constants c p z * b) • x = z • (b • x)
    rw [mul_smul]
    exact constant σ c p M q z (b • x)⟩

variable [T2Space X] (h : ProperSupport f M)

def complexLinear :
    let _ := complex σ c p M q
    source σ c p M q ≃ₗ[ℂ] target f p M q := by
  let _ := complex σ c p M q
  let _ := moduleAt σ p M q
  refine (SupportTrace.equiv σ c p M h q).toLinearEquiv ?_
  intro a x
  exact (congrArg (SupportTrace.equiv σ c p M h q)
    (StalkModule.constant_action c (im σ M q) p a x).symm).trans
    ((equiv_smul σ c p M h q (StalkModule.constants c p a) x).trans (constant σ c p M q a _))
end Oka.Grauert.TraceGerm
