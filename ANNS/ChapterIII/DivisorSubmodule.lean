module

public import ANNS.ChapterIII.DivisorSections

/-! # ANNS III.2.65. O(D) as a submodule of M on every open set -/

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

scoped instance fracModule (R : LocRingSpC) (U : Opens R.space) :
    Module (Sections R.space U) (M R U) := Module.compHom _ (incl R U)

theorem meromorphic_smul (a : Sections R.space U) (s : M R U) :
    a • s = incl R U a * s := rfl

def sections (D : Divisor R) (U : Opens R.space) :
    Submodule (Sections R.space U) (M R U) where
  carrier := {s | Allows D s}
  zero_mem' p u _ := ⟨0,by rw [map_zero,map_zero,zero_mul]⟩
  add_mem' {s t} hs ht p u hu := by
    obtain ⟨a,ha⟩ := hs p u hu
    obtain ⟨b,hb⟩ := ht p u hu
    exact ⟨a+b,by rw [map_add,ha,hb,map_add,add_mul]⟩
  smul_mem' a s hs p u hu := by
    obtain ⟨b,hb⟩ := hs p u hu
    refine ⟨germAt R p.property a * b,?_⟩
    rw [map_mul,hb,meromorphic_smul,map_mul,mul_assoc]
    rfl

abbrev O (D : Divisor R) (U : Opens R.space) := ↥(sections D U)

theorem mem_iff (hf : Defines D f) : s ∈ sections D U ↔ Holomorphic (s * f.val) :=
  allows_iff hf

def cutO (D : Divisor R) (i : V ≤ U) : O D U →+ O D V where
  toFun a := ⟨res i a.val, allows_res a.property i⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem cut_smul (i : V ≤ U) (a : Sections R.space U) (s : O D U) :
    cutO D i (a • s) = cut i a • cutO D i s := by
  apply Subtype.ext
  change res i (a • s.val) = cut i a • res i s.val
  rw [meromorphic_smul,map_mul,incl_cut,meromorphic_smul]

def groups (D : Divisor R) : R.space.toTopCat.Presheaf AddCommGrpCat.{0} where
  obj U := AddCommGrpCat.of (O D U.unop)
  map i := AddCommGrpCat.ofHom (cutO D i.unop.le)
  map_id _ := rfl
  map_comp _ _ := rfl

end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
