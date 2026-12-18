module

public import ANNS.ChapterIII.StalkInclusions

/-! # ANNS III.2.52. Transporting a smooth model along equality of two ideal stalks -/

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

namespace StalkComparison

open LocalComparison

variable (J K : DefiningIdeal R)

theorem model (p : J.base) (q : K.base) (hx : p.val = q.val)
    (h : ∀ᶠ y in 𝓝 p.val, J.atPoint y = K.atPoint y) (hm : ModeledAt K.object q n) :
    ModeledAt J.object p n := by
  obtain ⟨D,hd,ho,hp⟩ := mem_nhds_iff.mp h
  let U : Opens R.space := ⟨D,ho⟩
  let a : J.pre U := ⟨p,hp⟩
  let b : K.pre U := ⟨q,show q.val ∈ D from hx ▸ hp⟩
  have he : Agree J K U := fun _ hy ↦ hd hy
  let e := iso J K U he
  have hb : e.hom.val.base a = b := by
    apply Subtype.ext
    apply Subtype.ext
    exact (congrArg (fun f : source J U ⟶ R ↦ f.val.base a) (iso_comp J K U he)).trans hx
  let := OpenLift.incl_open J.object (J.pre U)
  let := OpenLift.incl_open K.object (K.pre U)
  have ht : ModeledAt (source K U) b n := ModeledAt.of_open (incl K U) hm
  have ha : e.inv.val.base b = a := by
    rw [← hb]
    exact congrArg (fun f : source J U ⟶ source J U ↦ f.val.base a) e.hom_inv_id
  exact (ht.ofIsoAt e.symm ha).open_image (incl J U)

theorem of_eq (p : J.base) (q : K.base) (hx : p.val = q.val)
    (hj : J.FiniteAt p.val) (hk : K.FiniteAt p.val) (he : J.atPoint p.val = K.atPoint p.val)
    (hm : ModeledAt K.object q n) : ModeledAt J.object p n :=
  model J K p q hx (eq_near J K hj hk he) hm

end StalkComparison

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
