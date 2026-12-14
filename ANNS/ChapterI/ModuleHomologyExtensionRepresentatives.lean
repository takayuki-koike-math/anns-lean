module

public import ANNS.ChapterI.ModuleHomologyRepresentatives
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! # Representatives through extension of an actual module complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
open CategoryTheory

namespace ANNS.ModuleHomologyRepresentatives

universe u v
variable {R : Type u} [Ring R] {ι κ : Type*} {c : ComplexShape ι} {c' : ComplexShape κ}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (e : ComplexShape.Embedding c c')
    (j : ι) (j' : κ) (hj : e.f j=j') (k : ι) (hk : c.next j=k)
    (k' : κ) (hk' : c'.next j'=k')
    (x : (K.extend e).X j')
    (hx : (forget₂ (ModuleCat R) Ab).map ((K.extend e).d j' k') x=0)
    (y : K.X j) (hy : (forget₂ (ModuleCat R) Ab).map (K.d j k) y=0)
    (hxy : ((K.extendXIso e hj).hom).hom x=y)

include hxy in
theorem extendCyclesIso_cyclesMk :
    ((K.extendCyclesIso e hj).hom).hom ((K.extend e).cyclesMk x k' hk' hx)=K.cyclesMk y k hk hy := by
  apply (ModuleCat.mono_iff_injective (K.iCycles j)).mp inferInstance
  have hh := congrArg (fun f : (K.extend e).cycles j' ⟶ K.X j ↦
    f.hom ((K.extend e).cyclesMk x k' hk' hx)) (K.extendCyclesIso_hom_iCycles e hj)
  change (K.iCycles j).hom (((K.extendCyclesIso e hj).hom).hom
    ((K.extend e).cyclesMk x k' hk' hx))=
      ((K.extendXIso e hj).hom).hom (((K.extend e).iCycles j').hom
        ((K.extend e).cyclesMk x k' hk' hx)) at hh
  calc
    _ = ((K.extendXIso e hj).hom).hom (((K.extend e).iCycles j').hom
        ((K.extend e).cyclesMk x k' hk' hx)) := hh
    _ = y := by
      rw [show ((K.extend e).iCycles j').hom ((K.extend e).cyclesMk x k' hk' hx)=x from
        (K.extend e).i_cyclesMk x k' hk' hx]
      exact hxy
    _ = _ := (K.i_cyclesMk y k hk hy).symm

include hxy in
theorem extendHomologyIso_cyclesMk :
    ((K.extendHomologyIso e hj).hom).hom
      (((K.extend e).homologyπ j').hom ((K.extend e).cyclesMk x k' hk' hx))=
        (K.homologyπ j).hom (K.cyclesMk y k hk hy) := by
  have hh := congrArg (fun f : (K.extend e).cycles j' ⟶ K.homology j ↦
    f.hom ((K.extend e).cyclesMk x k' hk' hx)) (K.homologyπ_extendHomologyIso_hom e hj)
  change ((K.extendHomologyIso e hj).hom).hom
      (((K.extend e).homologyπ j').hom ((K.extend e).cyclesMk x k' hk' hx))=
        (K.homologyπ j).hom (((K.extendCyclesIso e hj).hom).hom
          ((K.extend e).cyclesMk x k' hk' hx)) at hh
  rw [extendCyclesIso_cyclesMk K e j j' hj k hk k' hk' x hx y hy hxy] at hh
  exact hh

end ANNS.ModuleHomologyRepresentatives
