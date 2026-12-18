module

public import ANNS.ChapterIII.DivisorSubmodule

/-! # ANNS III.2.65. The frame 1/f and its inverse coordinate on every open subdomain -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

def frame (hf : Defines D f) : O D U :=
  ⟨(f⁻¹).val,(mem_iff hf).mpr ⟨1,(map_one _).trans f.inv_val.symm⟩⟩

def expand (hf : Defines D f) : Sections R.space U →ₗ[Sections R.space U] O D U where
  toFun a := a • frame hf
  map_add' a b := add_smul a b _
  map_smul' a b := mul_smul a b _

theorem expand_val (hf : Defines D f) (a : Sections R.space U) :
    (expand hf a).val = incl R U a * (f⁻¹).val := rfl

theorem expand_cancel (hf : Defines D f) (a : Sections R.space U) :
    (expand hf a).val * f.val = incl R U a := by
  rw [expand_val,mul_assoc,Units.inv_mul,mul_one]

theorem bijective_expand (hf : Defines D f) : Function.Bijective (expand hf) := by
  constructor
  · intro a b e
    apply incl_injective R U
    rw [← expand_cancel hf,← expand_cancel hf,e]
  intro a
  obtain ⟨b,hb⟩ := (mem_iff hf).mp a.property
  refine ⟨b,Subtype.ext (f.isUnit.mul_left_inj.mp ?_)⟩
  rw [expand_cancel,hb]

def coord (hf : Defines D f) : O D U ≃ₗ[Sections R.space U] Sections R.space U :=
  (LinearEquiv.ofBijective _ (bijective_expand hf)).symm

theorem coord_mul (hf : Defines D f) (a : O D U) :
    incl R U (coord hf a) = a.val * f.val := by
  rw [← expand_cancel hf]
  have e : expand hf (coord hf a) = a := (coord hf).symm_apply_apply a
  rw [e]

theorem coord_frame (hf : Defines D f) : coord hf (frame hf) = 1 := by
  apply incl_injective R U
  rw [coord_mul,map_one]
  exact f.inv_val

theorem coord_cut (hf : Defines D f) (i : V ≤ U) (a : O D U) :
    coord (hf.res i) (cutO D i a) = cut i (coord hf a) := by
  apply incl_injective R V
  rw [coord_mul,← incl_cut,coord_mul,map_mul]
  rfl

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
