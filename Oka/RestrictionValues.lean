module

public import Oka.RestrictionKernel

/-! Values of a restricted module are quotients by the full vanishing ideal, not just fibres over the residue fields. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}

scoped instance scalarRing (p : E) : CommRing (scalars D p) :=
  let _ := StalkRing.ring D p.val
  inferInstanceAs (CommRing (stalk S p.val ⧸ along D E p.val))

abbrev Value (M : SheafOfModules.{0} S) (p : E) :=
  let _ := StalkRing.ring D p.val
  let _ := structureAt c M p.val
  reducedVectors (along D E p.val) (ComplexStalk.G c M p.val)

scoped instance valueModule (M : SheafOfModules.{0} S) (p : E) :
    Module (scalars D p) (Value D c M p) :=
  let _ := StalkRing.ring D p.val
  let _ := structureAt c M p.val
  Module.instQuotientIdealSubmoduleHSMulTop _ (along D E p.val)

abbrev project (M : SheafOfModules.{0} S) (p : E) :
    let _ := structureAt c M p.val
    ComplexStalk.G c M p.val →ₗ[stalk S p.val] Value D c M p :=
  let _ := structureAt c M p.val
  (along D E p.val • (⊤ : Submodule (stalk S p.val) (ComplexStalk.G c M p.val))).mkQ

def atPoint (hp : p.val ∈ U) (s : Sec M U) : Value D c M p :=
  project D c M p (ComplexStalk.germ c M hp s)

theorem at_res (i : V ≤ U) (hp : p.val ∈ V) (s : Sec M U) :
    atPoint D c (p := p) hp (rst M i s) = atPoint D c (p := p) (i hp) s := by
  unfold atPoint
  rw [ComplexStalk.at_res]

theorem at_zero (hp : p.val ∈ U) :
    atPoint D c (p := p) hp (0 : Sec M U) = 0 := by
  unfold atPoint
  rw [ComplexStalk.at_zero,map_zero]

theorem at_add (hp : p.val ∈ U) (s t : Sec M U) :
    atPoint D c (p := p) hp (s + t) = atPoint D c (p := p) hp s + atPoint D c (p := p) hp t := by
  unfold atPoint
  rw [ComplexStalk.at_add,map_add]
end Oka.Grauert.Restriction
