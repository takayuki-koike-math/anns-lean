module

public import Oka.TraceTowerCoefficient

/-! Bundle the intrinsic stalk action on the cohomology of the inverse image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceTower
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

def H : ModuleCat.{0} (StalkRing.stalk S p) :=
  let _ := TraceGerm.moduleAt σ p M q
  ModuleCat.of (StalkRing.stalk S p) (target f p M q)

variable {M} {F : SheafOfModules.{0} R}

abbrev induced (v : M ⟶ N) :
    H σ p M q →ₗ[StalkRing.stalk S p] H σ p N q :=
  TraceGerm.map σ p q v

theorem induced_apply (v : M ⟶ N) (x : H σ p M q) :
    induced σ p q v x = rightMap f p v q x := rfl

theorem induced_id (x : H σ p M q) : induced σ p q (𝟙 M) x = x :=
  right_id p M (f := f) q x

theorem induced_comp (v : M ⟶ N) (w : N ⟶ F) (x : H σ p M q) :
    induced σ p q (v ≫ w) x = induced σ p q w (induced σ p q v x) := by
  have e : traceMap f p (v ≫ w) = traceMap f p v ≫ traceMap f p w := by
    unfold traceMap CompactTrace.map
    rw [Functor.map_comp,Functor.map_comp]
  rw [induced_apply,rightMap,e,Sheaf.H.map_comp_apply]
  rfl
end Oka.Grauert.TraceTower
