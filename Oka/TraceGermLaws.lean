module

public import Oka.TraceGermAction

/-! Naturality and the ring laws for the stalk action before taking cohomology. -/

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
variable (p : Y)
variable (M : SheafOfModules.{0} R) {N : SheafOfModules.{0} R}

theorem scalar_one : scalar σ p M 1 = 𝟙 _ := by
  have h : p ∈ (⊤ : Opens Y) := trivial
  rw [← map_one (StalkRing.germ S h),scalar_germ,map_one,TraceScalar.one]

theorem scalar_zero : scalar σ p M 0 = 0 := by
  have h : p ∈ (⊤ : Opens Y) := trivial
  rw [← map_zero (StalkRing.germ S h),scalar_germ,map_zero,TraceScalar.zero]

theorem scalar_add (z w : StalkRing.stalk S p) :
    scalar σ p M (z+w) = scalar σ p M z + scalar σ p M w := by
  obtain ⟨U,h,a,b,rfl,rfl⟩ := StalkRing.pair z w
  rw [← map_add,scalar_germ,scalar_germ,scalar_germ,map_add,TraceScalar.add]

theorem scalar_mul (z w : StalkRing.stalk S p) :
    scalar σ p M (z*w) = scalar σ p M w ≫ scalar σ p M z := by
  obtain ⟨U,h,a,b,rfl,rfl⟩ := StalkRing.pair z w
  rw [← map_mul,scalar_germ,scalar_germ,scalar_germ,map_mul,TraceScalar.mul]

theorem scalar_natural (a : M ⟶ N) (z : StalkRing.stalk S p) :
    scalar σ p M z ≫ traceMap f p a = traceMap f p a ≫ scalar σ p N z := by
  obtain ⟨V,_,hv,b,rfl⟩ := StalkRing.repr z (show p ∈ (⊤ : Opens Y) from trivial)
  rw [scalar_germ,scalar_germ]
  exact TraceScalar.natural (contained p f hv) (pull σ V b) a
end Oka.Grauert.TraceGerm
