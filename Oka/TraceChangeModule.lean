module

public import Oka.TraceFamilyIntrinsic
public import Oka.TraceFamilyExact
public import Oka.IdealTowerSingleton

/-! Reduction of fibre cohomology by an ideal of the base stalk. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceChange
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase IdealFamily
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable (p : Y)
variable {M N : SheafOfModules.{0} R}
variable (q : ℕ) (J : Ideal (StalkRing.stalk S p)) (v : M ⟶ N)

abbrev multiples (M : SheafOfModules.{0} R) :
    let _ := TraceGerm.moduleAt σ p M q
    Submodule (StalkRing.stalk S p) (target f p M q) :=
  let _ := TraceGerm.moduleAt σ p M q
  J • (⊤ : Submodule (StalkRing.stalk S p) (target f p M q))

def Reduces : Prop :=
  let _ := TraceGerm.moduleAt σ p M q
  let _ := TraceGerm.moduleAt σ p N q
  Function.Surjective (TraceGerm.map σ p q v) ∧
    LinearMap.ker (TraceGerm.map σ p q v) = multiples σ p q J M

def quotientEquiv (t : Reduces σ p q J v) :
    let _ := TraceGerm.moduleAt σ p M q
    let _ := TraceGerm.moduleAt σ p N q
    (target f p M q ⧸ multiples σ p q J M) ≃ₗ[StalkRing.stalk S p] target f p N q := by
  let _ := TraceGerm.moduleAt σ p M q
  let _ := TraceGerm.moduleAt σ p N q
  exact (Submodule.quotEquivOfEq _ _ t.2.symm).trans
    ((TraceGerm.map σ p q v).quotKerEquivOfSurjective t.1)

theorem apply_mk (t : Reduces σ p q J v) (x : target f p M q) :
    let _ := TraceGerm.moduleAt σ p M q
    let _ := TraceGerm.moduleAt σ p N q
    quotientEquiv σ p q J v t (Submodule.Quotient.mk x) = rightMap f p v q x := rfl

theorem killed (t : Reduces σ p q J v) {z : StalkRing.stalk S p} (hz : z ∈ J)
    (x : target f p N q) :
    let _ := TraceGerm.moduleAt σ p N q
    z • x = 0 := by
  let _ := TraceGerm.moduleAt σ p M q
  let _ := TraceGerm.moduleAt σ p N q
  obtain ⟨y,rfl⟩ := t.1 x
  change z • TraceGerm.map σ p q v y = 0
  rw [← map_smul,← LinearMap.mem_ker,t.2]
  exact Submodule.smul_mem_smul hz Submodule.mem_top
end Oka.Grauert.TraceChange
