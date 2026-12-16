module

public import Oka.OpenLift
public import Oka.ModuleSupport
public import Oka.ParameterUnits

/-! Support commutes with restriction of module sheaves and of higher direct images to open subspaces. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Locality
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Stein.Open
variable (U : Opens Y) (x : U)



theorem support_iso {F G : SheafOfModules.{0} S} (e : F ≅ G) :
    moduleSupport F = moduleSupport G :=
  Subset.antisymm (support_le (ZeroOn.iso e (zero_off G)))
    (support_le (ZeroOn.iso e.symm (zero_off F)))

theorem open_support (L : SheafOfModules.{0} S) :
    x ∈ moduleSupport (Open.restrict U L) ↔ x.val ∈ moduleSupport L := by
  refine ⟨fun h => support_restrict L U h,fun h => ?_⟩
  rintro ⟨V,hv,he⟩
  apply h
  refine ⟨up U V,(up_mem U x).mpr hv,?_⟩
  intro W i s
  let j := Open.cut U W
  let k := down_le U (i.trans (up_le U))
  have e : rst L j s = 0 := he (Open.lift U i) (rst L j s)
  have d := congrArg (rst L k) e
  rwa [rst_rst,rst_id,rst_zero] at d

theorem support_eq (L : SheafOfModules.{0} S) :
    moduleSupport (Open.restrict U L) = Subtype.val ⁻¹' moduleSupport L :=
  Set.ext fun z => open_support U z L

theorem image_support (M : SheafOfModules.{0} R) (q : ℕ) :
    x ∈ moduleSupport (Parameter.image (openLift u U) (Open.restrict (pre f U) M) q) ↔
      x.val ∈ moduleSupport (Parameter.image u M q) := by
  have e : Open.restrict U (Parameter.image u M q) ≅
      Parameter.image (openLift u U) (Open.restrict (pre f U) M) q :=
    open_base_change u.σ U M q
  rw [← support_iso e,open_support]

end Oka.Grauert.Locality
