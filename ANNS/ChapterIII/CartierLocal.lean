module

public import ANNS.ChapterIII.CartierSheaf

/-! # ANNS III.2.67. Local equations, compatibility up to a unique holomorphic unit, and the kernel -/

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

def value (R : LocRingSpC) (x : R.space) : Divisor R →* Fiber R x where
  toFun d := d.val ⟨x,trivial⟩
  map_mul' _ _ := rfl
  map_one' := rfl

theorem ext {D E : Divisor R} (he : ∀ x, value R x D = value R x E) : D = E :=
  Subtype.ext (funext fun x ↦ he x.val)

theorem principal_eq_iff (f g : (M R U)ˣ) :
    principal R U f = principal R U g ↔ f/g ∈ (holUnits R U).range := by
  rw [holUnits_local,Subtype.ext_iff,funext_iff]
  exact forall_congr' fun p ↦ by
    rw [map_div]
    exact class_eq

theorem kernel (R : LocRingSpC) (U : Opens R.space) :
    (principal R U).ker = (holUnits R U).range := by
  apply Subgroup.ext
  intro f
  rw [MonoidHom.mem_ker]
  simpa only [map_one,div_one] using principal_eq_iff f 1

def Defines (D : Divisor R) (f : (M R U)ˣ) : Prop :=
  principal R U f = restrict le_top D

theorem defines_iff {D : Divisor R} {f : (M R U)ˣ} :
    Defines D f ↔ ∀ p : U, classAt R p f = value R p.val D := by
  rw [Defines,Subtype.ext_iff,funext_iff]
  rfl

theorem Defines.res {D : Divisor R} {f : (M R U)ˣ} (hf : Defines D f) (i : V ≤ U) :
    Defines D (resUnit i f) := congrArg (restrict i) hf

theorem Defines.overlap {D : Divisor R} {f : (M R U)ˣ} {g : (M R V)ˣ}
    (hf : Defines D f) (hg : Defines D g) (i : W ≤ U) (j : W ≤ V) :
    ∃! a : (Sections R.space W)ˣ, holUnits R W a = resUnit i f / resUnit j g := by
  obtain ⟨a,ha⟩ := (principal_eq_iff _ _).mp ((hf.res i).trans (hg.res j).symm)
  exact ⟨a,ha,fun b hb ↦ holUnits_injective _ _ (hb.trans ha.symm)⟩

theorem local_equation (D : Divisor R) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ f : (M R U)ˣ, Defines D f := by
  obtain ⟨U,hx,_,f,he⟩ := D.property ⟨x,trivial⟩
  exact ⟨U,hx,f,defines_iff.mpr he⟩

def Effective (D : Divisor R) : Prop := ∀ x : R.space, ∃ (U : Opens R.space), x ∈ U ∧
  ∃ (a : Sections R.space U) (ha : Regular R a), Defines D (liftUnit ha)

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
