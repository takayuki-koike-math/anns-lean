module

public import ANNS.ChapterIII.FiberCechDegreeOne

/-! # ANNS III.2.206–209. Injection of first Čech classes into II.3.61 without an acyclicity assumption -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1810000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.CechOne

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison
open Set Function
attribute [local instance] OrderedCech.has_ext
variable {X : TopCat.{0}} {I J : Type} {U : I → Opens X} {W : Opens X}
variable {F : AbSheaf X}

variable {R : Sheaf (Opens.grothendieckTopology X) RingCat.{0}}
    (M : SheafOfModules.{0} R)

abbrev ab := (Underlying.forgetAb R).obj M
abbrev HOne := (Underlying.D R 1).obj M
abbrev C (U : I → Opens X) (q : ℕ) := A (ab M) U q

def inject (hu : iSup U = ⊤) : Hc (ab M) U 1 →+ HOne M :=
  (Underlying.compare M 1).symm.toAddMonoidHom.comp (kappa (ab M) 1 hu)

theorem injective (hu : iSup U = ⊤) : Injective (inject M hu) :=
  (Underlying.compare M 1).symm.injective.comp (degree_one_inj (ab M) hu)

def derived (hu : iSup U = ⊤) (t : C M U 1) (ht : d (ab M) U 1 t = 0) : HOne M :=
  inject M hu (cl t ht)

theorem derived_zero (hu : iSup U = ⊤) (t : C M U 1) (ht : d (ab M) U 1 t = 0) :
    derived M hu t ht = 0 ↔ ∃ v : C M U 0, d (ab M) U 0 v = t := by
  unfold derived
  rw [← map_zero (inject M hu),(injective M hu).eq_iff,cl_zero_iff]

theorem derived_eq (hu : iSup U = ⊤) (t s : C M U 1)
    (ht : d (ab M) U 1 t = 0) (hs : d (ab M) U 1 s = 0) :
    derived M hu t ht = derived M hu s hs ↔
      ∃ v : C M U 0, d (ab M) U 0 v = t - s := by
  unfold derived
  rw [(injective M hu).eq_iff,cl_change]

theorem derived_refine {V : J → Opens X} (r : Refinement U V) (hu : iSup U = ⊤)
    (hv : iSup V = ⊤) (t : C M U 1) (ht : d (ab M) U 1 t = 0) :
    derived M hv (pull (ab M).obj r 1 t) (by rw [d_pull,ht,map_zero]) = derived M hu t ht := by
  apply (Underlying.compare M 1).injective
  change (Underlying.compare M 1) ((Underlying.compare M 1).symm (kappa _ _ hv _)) =
    (Underlying.compare M 1) ((Underlying.compare M 1).symm (kappa _ _ hu _))
  rw [AddEquiv.apply_symm_apply,AddEquiv.apply_symm_apply,← cl_pull r t ht,kappa_refine]

end ANNS.ChapterIII.FiberExpansion.CechOne
