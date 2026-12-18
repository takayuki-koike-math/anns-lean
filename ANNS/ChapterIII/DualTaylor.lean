module

public import ANNS.ChapterIII.StalkToGerm
public import Mathlib.Algebra.DualNumber

/-! # ANNS III.2.31(ii). Value and first derivative define a homomorphism to the dual numbers -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace DoublePoint

variable {D E : Opens ℂ}

open Oka TrivSqZeroExt
open scoped DualNumber

def jetFun (s : HolGerm ℂ) : DualNumber ℂ := ⟨HolGerm.value s,deriv s.representative 0⟩

theorem jetFun_ofFun (f : ℂ → ℂ) (hf : AnalyticAt ℂ f 0) :
    jetFun (HolGerm.ofFun f hf) = (⟨f 0,deriv f 0⟩ : DualNumber ℂ) := by
  let s := HolGerm.ofFun f hf
  have he : s.representative =ᶠ[𝓝 0] f := Germ.coe_eq.mp s.representative_germ
  exact TrivSqZeroExt.ext rfl he.deriv_eq

theorem germ_fun (z : HolGerm ℂ) :
    ∃ f : ℂ → ℂ, ∃ h : AnalyticAt ℂ f 0, z = HolGerm.ofFun f h :=
  ⟨z.representative,z.representative_analytic,Subtype.ext z.representative_germ.symm⟩

def jet : HolGerm ℂ →+* DualNumber ℂ where
  toFun := jetFun
  map_zero' := by
    change jetFun (HolGerm.ofFun (fun _ ↦ 0) analyticAt_const) = _
    rw [jetFun_ofFun,deriv_const]; rfl
  map_one' := by
    change jetFun (HolGerm.ofFun (fun _ ↦ 1) analyticAt_const) = _
    rw [jetFun_ofFun,deriv_const]; rfl
  map_add' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := germ_fun a
    obtain ⟨g,hg,rfl⟩ := germ_fun b
    change jetFun (HolGerm.ofFun (f+g) (hf.add hg)) = _
    rw [jetFun_ofFun,jetFun_ofFun,jetFun_ofFun,deriv_add hf.differentiableAt hg.differentiableAt]
    rfl
  map_mul' := by
    intro a b
    obtain ⟨f,hf,rfl⟩ := germ_fun a
    obtain ⟨g,hg,rfl⟩ := germ_fun b
    change jetFun (HolGerm.ofFun (f*g) (hf.mul hg)) = _
    rw [jetFun_ofFun,jetFun_ofFun,jetFun_ofFun,deriv_mul hf.differentiableAt hg.differentiableAt,
      add_comm]
    rfl

end DoublePoint

end Atlas

end ANNS.ChapterIII.ComplexGeometry
