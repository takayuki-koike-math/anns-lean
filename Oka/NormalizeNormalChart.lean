module

public import Oka.NormalizeNormalLift

/-! The normalization is a biholomorphism over any open set of normal points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {a : Functions X} {b : Branch A → ℂ}

/-- On any open set of normal points the projection is a homeomorphism. -/
def normalEquiv (a : Atlas A) (h : ∀ x ∈ U, NormalAt A x) : above A U ≃ₜ U where
  toFun w := ⟨w.val.base,w.property⟩
  invFun x := ⟨lift a x.val,lift_mem a x.property⟩
  left_inv w := Subtype.ext ((h _ w.property).lift_eq a)
  right_inv x := Subtype.ext (base_lift a x.val)
  continuous_toFun := ((continuous_base A).comp continuous_subtypeVal).subtype_mk _
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn (lift a) U from
      fun x hx => ((h x hx).continuous a).continuousWithinAt)

def normalInverse (a : Atlas A) (h : ∀ x ∈ U, NormalAt A x) :
    Grauert.Map (onOpen A U) (onOpen (functions A) (above A U))
      (SteinFactor.hom (normalEquiv a h).symm) := by
  apply ofHol
  intro x b hb
  obtain ⟨f,hf,e⟩ := hol_open_iff.mp hb
  exact hol_open_iff.mpr ⟨_,(h _ x.property).pull a hf,fun y => e ((normalEquiv a h).symm y)⟩

theorem normal_chart (a : Atlas A) (h : ∀ x ∈ U, NormalAt A x) :
    Chart (onOpen (functions A) (above A U)) (onOpen A U) (normalEquiv a h) :=
  SteinFactor.biholomorphic (e := normalEquiv a h)
    (Locality.sub_map (projectionMap A) U) (normalInverse a h)
end Oka.Grauert.Normalize
