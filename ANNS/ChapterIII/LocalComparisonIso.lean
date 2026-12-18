module

public import ANNS.ChapterIII.LocalComparison

/-! # ANNS III.2.31(iii). Isomorphism over an open and transfer of local dimension -/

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

namespace LocalComparison

variable (J K : DefiningIdeal R) (U : Opens R.space)

variable (h : Agree J K U)

def iso : source J U ≅ source K U where
  hom := arrow J K U h
  inv := arrow K J U fun p hp ↦ (h p hp).symm
  hom_inv_id := by
    have := ambient_mono J U
    rw [← cancel_mono (ambient J U),Category.assoc,arrow_comp,arrow_comp,Category.id_comp]
  inv_hom_id := by
    have := ambient_mono K U
    rw [← cancel_mono (ambient K U),Category.assoc,arrow_comp,arrow_comp,Category.id_comp]

theorem iso_comp : (iso J K U h).hom ≫ ambient K U = ambient J U :=
  arrow_comp J K U h

theorem open_pure (hK : PureDim K.object n) : PureDim (source K U) n := by
  let m : Modeled K.object := fun y ↦ ⟨n,hK y⟩
  let t := m.restrict (K.pre U)
  intro p
  obtain ⟨r,hr⟩ := t p
  have := OpenLift.incl_open K.object (K.pre U)
  have e : r = n := (hr.open_image (incl K U)).unique (hK _)
  exact e ▸ hr

include h in
theorem modeled (hK : PureDim K.object n) (p : J.base) (hp : p.val ∈ U) :
    ModeledAt J.object p n := by
  let e := iso J K U h
  let q : (source J U).space := ⟨p,hp⟩
  have m : ModeledAt (source J U) q n :=
    (open_pure K U hK (e.hom.val.base q)).ofIsoAt e.symm
      (congrArg (fun f : source J U ⟶ source J U ↦ f.val.base q) e.hom_inv_id)
  have := OpenLift.incl_open J.object (J.pre U)
  exact m.open_image (incl J U)

end LocalComparison

end ANNS.ChapterIII.ComplexGeometry
