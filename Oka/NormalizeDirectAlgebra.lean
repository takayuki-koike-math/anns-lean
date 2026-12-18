module

public import Oka.NormalizeRingStalkIso

/-! The actual ring stalk of a direct image, with its canonical base algebra action. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j}

/-- The stalk of j_* O_Y, indexed by the given morphism for the algebra action. -/
abbrev directStalk (_u : Grauert.Map B A j) (p : X) := stalk (directRing j B.R) p

scoped instance commDirect (u : Grauert.Map B A j) (p : X) : CommRing (directStalk u p) :=
  { (inferInstance : Ring (stalk (directRing j B.R) p)) with
    mul_comm := by
      intro x y
      obtain ⟨U,h,s,t,rfl,rfl⟩ := StalkRing.pair x y
      rw [← map_mul,← map_mul]
      apply congrArg (germ (directRing j B.R) h)
      apply B.ext (U := pre j U)
      intro y
      rw [map_mul,map_mul,mul_comm] }

scoped instance directAlgebra (u : Grauert.Map B A j) (p : X) :
    Algebra (baseStalk A p) (directStalk u p) :=
  (atRingStalk u.ringMap p).toAlgebra

theorem direct_scalar (u : Grauert.Map B A j) (x : baseStalk A p) :
    algebraMap (baseStalk A p) (directStalk u p) x = atRingStalk u.ringMap p x := rfl

theorem direct_germ (u : Grauert.Map B A j) (hp : p ∈ U) (s : Coeff A.R U) :
    algebraMap (baseStalk A p) (directStalk u p) (germ A.R hp s) =
      germ (directRing j B.R) hp (pull u.ringMap U s) :=
  atRingStalk_germ u.ringMap hp s
end Oka.Grauert.Normalize
