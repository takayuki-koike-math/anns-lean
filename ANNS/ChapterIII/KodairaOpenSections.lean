module

public import ANNS.ChapterIII.KodairaOpenRead
public import ANNS.ChapterIII.SumBundleMaps

/-! # ANNS III.2.136. Values and extension by zero from an open and closed piece -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open Hodge
variable {L L' : HolBundle.Object A 1}
  {M M' : HolBundle.Object (A.openAtlas U) 1} {y : U} {D : Opens U}

def sectionAt (L : HolBundle.Object A 1) (t : sec L.sheaf ⊤) (z : X) : L.V z :=
  L.data.predicate.ev t ⟨z,trivial⟩

theorem good_sectionAt (L : HolBundle.Object A 1) (t : sec L.sheaf ⊤) (z : X) :
    L.data.Good (sectionAt L t) z :=
  (L.data.section_criterion _ _ (fun _ => rfl)).mp (L.data.ev_section t) z trivial

def ofGood (L : HolBundle.Object A 1) (s : ∀ x,L.V x) (h : ∀ z,L.data.Good s z) :
    sec L.sheaf ⊤ :=
  L.data.ofSection ((L.data.section_criterion (fun y => s y.val) s (fun _ => rfl)).mpr
    fun _ _ => h _)

theorem sectionAt_ofGood (L : HolBundle.Object A 1) (s : ∀ x,L.V x) (h : ∀ z,L.data.Good s z)
    (z : X) : sectionAt L (ofGood L s h) z = s z :=
  L.data.ev_ofSection ((L.data.section_criterion (fun y : (⊤ : Opens X) => s y.val) s
    (fun _ => rfl)).mpr fun _ _ => h _) ⟨z,trivial⟩

def inFrame (L : HolBundle.Object A 1) (e : L.data.Frame T) (t : sec L.sheaf ⊤) (z : X) : ℂ :=
  e.read z (sectionAt L t z) 0

theorem read_point (L : HolBundle.Object A 1) (e : L.data.Frame T) (t : sec L.sheaf ⊤)
    (z : T) : (readSection L e le_rfl (resM le_top t) 0).val z = inFrame L e t z.val := rfl

theorem value_eq (L : HolBundle.Object A 1) (e : L.data.Frame T) (hx : x ∈ T)
    (t : sec L.sheaf ⊤) : value L e hx t = inFrame L e t x :=
  (Atlas.value (readSection L e le_rfl (resM le_top t) 0) ⟨x,hx⟩).trans (read_point L e t _)

theorem inFrame_good (L : HolBundle.Object A 1) (e : L.data.Frame T) (hx : x ∈ T)
    (t : sec L.sheaf ⊤) : A.Good (inFrame L e t) x :=
  good_pi.mp ((e.good_iff hx).mp (good_sectionAt L t x)) 0

namespace AlongOpen

variable (a : AlongOpen L M) (hu : IsClosed (U : Set X))

def pad (t : sec M.sheaf ⊤) (z : X) : L.V z :=
  if h : z ∈ U then a.iso ⟨z,h⟩ (sectionAt M t ⟨z,h⟩) else 0

theorem pad_in (t : sec M.sheaf ⊤) (y : U) :
    a.pad t y.val = a.iso y (sectionAt M t y) := by
  rw [pad,dite_eq_left y.property]

include hu in
theorem pad_good (t : sec M.sheaf ⊤) (z : X) : L.data.Good (a.pad t) z := by
  by_cases hz : z ∈ U
  · exact (a.regular (a.pad t) (sectionAt M t) (y := ⟨z,hz⟩)
      (Eventually.of_forall fun w => (a.pad_in t w).symm)).mp (good_sectionAt M t _)
  apply Atlas.RegularAt.congr (Presentation.DirectSum.zero_section L.data)
  filter_upwards [hu.isOpen_compl.eventually_mem hz] with w hw
  change w ∉ U at hw
  rw [pad,dite_eq_right hw]

def liftSection (hu : IsClosed (U : Set X)) (t : sec M.sheaf ⊤) : sec L.sheaf ⊤ :=
  ofGood L (a.pad t) (a.pad_good hu t)

theorem lift_read (hu : IsClosed (U : Set X)) (e : L.data.Frame T) (t : sec M.sheaf ⊤)
    (hy : y.val ∈ T) :
    inFrame L e (a.liftSection hu t) y.val = inFrame M (a.frame e) t y := by
  rw [inFrame,liftSection,sectionAt_ofGood,pad_in,inFrame,a.frame_read e hy]

theorem lift_off (hu : IsClosed (U : Set X)) (t : sec M.sheaf ⊤)
    (hx : x ∉ U) : sectionAt L (a.liftSection hu t) x = 0 := by
  rw [liftSection,sectionAt_ofGood,pad,dite_eq_right hx]

end AlongOpen

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
