module

public import ANNS.ChapterIII.SmoothSubspace

/-! # ANNS III.2.44. Independence of the ambient open neighbourhood -/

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

open DefiningIdeal
namespace SmoothLocus

open ClosedChart
variable (i : R ⟶ T) [hi : LocallyRingedSpace.IsOpenImmersion i.val] (E : Set T.space)

theorem open_iff : At T E (i.val.base x) n ↔ At R (i.val.base ⁻¹' E) x n := by
  let J := vanishing T E
  let K := vanishing R (i.val.base ⁻¹' E)
  let e := iso J K i (open_matches i E)
  have h (p : (subset J i).space) :
      i.val.base (K.j (e.hom.val.base p)) = J.j p.val :=
    congrArg (fun f : subset J i ⟶ T ↦ f.val.base p) (iso_comp J K i (open_matches i E))
  have := OpenLift.incl_open J.object (window J i)
  constructor
  · rintro ⟨p,hp,hm⟩
    let y : (subset J i).space := ⟨p,x,hp.symm⟩
    have hy := ModeledAt.of_open (x := y) (incl J i) hm
    exact ⟨e.hom.val.base y,hi.base_open.injective ((h y).trans hp),hy.ofIsoAt e rfl⟩
  rintro ⟨q,hq,hm⟩
  let y := e.inv.val.base q
  have he : e.hom.val.base y = q :=
    congrArg (fun f : K.object ⟶ K.object ↦ f.val.base q) e.inv_hom_id
  refine ⟨y.val,?_,(hm.ofIsoAt e.symm (y := y) rfl).open_image (incl J i)⟩
  exact (h y).symm.trans (congrArg (fun z : K.base ↦ i.val.base z.val) he |>.trans
    (congrArg i.val.base hq))

theorem open_image (h : At R (i.val.base ⁻¹' E) x n) : At T E (i.val.base x) n :=
  (open_iff i E).mpr h

theorem congr (h : A =ᶠ[𝓝 x] B) : At R A x n ↔ At R B x n := by
  obtain ⟨D,hd,ho,hx⟩ := mem_nhds_iff.mp h
  let V : Opens R.space := ⟨D,ho⟩
  let i := LocRingSpC.inclusion R V
  have := OpenLift.incl_open R V
  let p : V := ⟨x,hx⟩
  have he : i.val.base ⁻¹' A = i.val.base ⁻¹' B :=
    Set.ext fun z ↦ hd (show (z : V).val ∈ D from z.property)
  change At R A (i.val.base p) n ↔ At R B (i.val.base p) n
  rw [open_iff i,open_iff i B,he]

end SmoothLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
