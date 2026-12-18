module

public import Oka.FlatLiftComparison
public import Oka.TraceStabilityUniform
public import Oka.TraceTensorPoint

/-! The formal function estimates give the additive level hypotheses in every cohomological degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceLift
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule RegularSequence IdealFamily TraceTensor
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (d : ℂ →+* Coeff R ⊤) {P Q : Ideals S} {v : M ⟶ N}
variable (x : Fiber f p)
variable [T2Space Y] (b : Atlas B)
open TraceFormal TraceTower StalkRing

def levels (M : SheafOfModules.{0} R) : FlatLift.Levels (H u.σ p M q) where
  group n := AddCommGrpCat.of (level u q p d (pointIdeal D p) M n)
  send n := (send u q p d (pointIdeal D p) M n).toAddMonoidHom
  down {_ _} e := (down u q p d M (point_local D b p) e).toAddMonoidHom

variable [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (hf : ProperSupport f M) (hM : Coherent R M)

include c a hf hM in
theorem estimates :
    let _ := StalkRing.ring D p
    FlatLift.Estimates (levels u q p d b M) (maximal D p) := by
  let _ := StalkRing.ring D p
  intro _ n
  obtain ⟨m,h,e⟩ := TraceStability.estimates u c p d a b hf hM (point_local D b p) n
  obtain ⟨k,t⟩ := e m le_rfl q
  refine ⟨m,h,fun x hx => ?_,fun z => ?_⟩
  · have r : IdealFamily.power D (pointIdeal D p) n p = maximal D p ^ n := by
      change Components.along D {p} p ^ n = _
      rw [along_point]
    rw [← r]
    exact k hx
  · have y := LinearMap.mem_range_self (down u q p d M (point_local D b p) h) z
    rw [t] at y
    exact y
end Oka.Grauert.TraceLift
