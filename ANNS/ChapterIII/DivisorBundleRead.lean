module

public import ANNS.ChapterIII.DivisorBundle
public import ANNS.ChapterIII.DivisorCanonicalZeros

/-! # ANNS III.2.65. Division by the canonical section, with the actual bundle trivializations of III.2.12 -/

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

open HolBundle Descent

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}

open ANNS.ChapterII.Ringed.Descent.Frame (sec resM)
open BundleSections

variable (J : Divisor A.object) {T : Opens X}

def divide (T : Opens X) :
    sec (bundle A J).sheaf T ≃ₗ[Sections A.object.space T] O J T where
  toFun u := (sectionIso J).inv.val.app (op T) u
  invFun a := (sectionIso J).hom.val.app (op T) a
  left_inv u := congrArg (fun k : (bundle A J).sheaf ⟶ (bundle A J).sheaf ↦
    k.val.app (op T) u) (sectionIso J).inv_hom_id
  right_inv a := congrArg (fun k : sheaf J ⟶ sheaf J ↦
    k.val.app (op T) a) (sectionIso J).hom_inv_id
  map_add' u v := map_add ((sectionIso J).inv.val.app (op T)).hom u v
  map_smul' a u := map_smul ((sectionIso J).inv.val.app (op T)).hom a u

theorem divide_res {Z : Opens X} (h : Z ≤ T) (u : sec (bundle A J).sheaf T) :
    divide J Z (resM h u) = cutO J h (divide J T u) :=
  PresheafOfModules.naturality_apply (sectionIso J).inv.val (homOfLE h).op u

theorem recover_value (e : Equation J) (i : T ≤ e.domain) (a : O J T) (x : T) :
    (bundle A J).data.read e x.val
      ((bundle A J).data.predicate.ev ((divide J T).symm a) x) 0 =
        A.object.value x (coord (e.defines.res i) a) := by
  have eq := congrFun (Gluing.recover_read (A := A) (frames J) e i a x) 0
  exact eq.trans (Atlas.value _ _).symm

theorem divide_value (e : Equation J) (i : T ≤ e.domain)
    (u : sec (bundle A J).sheaf T) (x : T) :
    (bundle A J).data.read e x.val ((bundle A J).data.predicate.ev u x) 0 =
        A.object.value x (coord (e.defines.res i) (divide J T u)) := by
  rw [← recover_value,LinearEquiv.symm_apply_apply]

def bundleSection (hJ : Effective J) : sec (bundle A J).sheaf ⊤ :=
  (divide J ⊤).symm (canonical hJ)

theorem divide_canonical (hJ : Effective J) :
    (divide J ⊤ (bundleSection J hJ)).val = sigma J := by
  rw [bundleSection,LinearEquiv.apply_symm_apply]
  rfl


end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
