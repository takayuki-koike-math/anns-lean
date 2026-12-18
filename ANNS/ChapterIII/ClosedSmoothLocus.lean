module

public import ANNS.ChapterIII.SmoothSubspace
public import ANNS.ChapterIII.TwoQuotients

/-! # ANNS III.2.44. Embedding independence for a closed subspace -/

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

variable (J : DefiningIdeal R) (Z : Set J.base)

theorem supported_image :
    J.Vanishes (vanishing R (J.j '' Z)).inclusionMap := by
  intro U s hs
  apply (kernel_iff _ s).mpr
  apply (vanishing_iff s).mpr
  rintro p ⟨z,_,hz⟩
  have hp : p.val ∈ J.support := hz ▸ z.property
  exact J.mem_support_iff.mp hp U p.property s hs

def closedChart : (vanishing J.object Z).object ≅ (vanishing R (J.j '' Z)).object :=
  IteratedQuotient.iso J _ _ (closed_matches J Z) (supported_image J Z)

theorem closedChart_base (p : (vanishing J.object Z).base) :
    (vanishing R (J.j '' Z)).j ((closedChart J Z).hom.val.base p) = J.j p.val :=
  congrArg (fun f : (vanishing J.object Z).object ⟶ R ↦ f.val.base p)
    (IteratedQuotient.iso_comp J _ _ (closed_matches J Z) (supported_image J Z))

theorem closed_iff (p : J.base) : At R (J.j '' Z) p.val n ↔ At J.object Z p n := by
  let K := vanishing R (J.j '' Z)
  let e := closedChart J Z
  constructor
  · rintro ⟨q,hq,hm⟩
    let w := e.inv.val.base q
    have he : e.hom.val.base w = q :=
      congrArg (fun f : K.object ⟶ K.object ↦ f.val.base q) e.inv_hom_id
    exact ⟨w,Subtype.ext ((closedChart_base J Z w).symm.trans
      ((congrArg K.j he).trans hq)),hm.ofIsoAt e.symm rfl⟩
  rintro ⟨q,hq,hm⟩
  exact ⟨e.hom.val.base q,(closedChart_base J Z q).trans (congrArg J.j hq),
    hm.ofIsoAt e rfl⟩

end SmoothLocus

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
