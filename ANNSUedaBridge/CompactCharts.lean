module

public import ANNS.ChapterIII.HolomorphicClosed
public import Oka.ChartRelations

/-! # ANNS IV.2.27. Coordinate tests for compact convergence on surface charts. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open ANNS.ChapterIII Oka.AnalyticSheaf
open scoped Manifold ContDiff Classical
namespace Functions
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X] {U V : Opens X}
variable {x p : X}


def lift (f : C(U,ℂ)) (x : X) : ℂ :=
  if h : x ∈ U then f ⟨x,h⟩ else 0

omit [ChartedSpace (ℂ × ℂ) X] in
theorem lift_val (f : C(U,ℂ)) (hx : x ∈ U) : lift f x = f ⟨x,hx⟩ :=
  dite_eq_left hx

def pair := ContinuousLinearEquiv.finTwoArrow ℂ ℂ

def region (U : Opens X) (p : X) : Opens (Fin 2 → ℂ) :=
  let e := chartAt (ℂ × ℂ) p
  ⟨pair ⁻¹' (e.target ∩ e.symm ⁻¹' U), (e.symm.continuousOn.isOpen_inter_preimage
    e.open_target U.isOpen).preimage pair.continuous⟩

def back (U : Opens X) (p : X) : C(region U p, U) := by
  let e := chartAt (ℂ × ℂ) p
  refine ⟨fun z => ⟨e.symm (pair z.val),z.property.2⟩,?_⟩
  exact (e.symm.continuousOn.comp_continuous
    (pair.continuous.comp continuous_subtypeVal) (fun z => z.property.1)).subtype_mk _

theorem into_region (hp : x ∈ (chartAt (ℂ × ℂ) p).source) (hx : x ∈ U) :
    pair.symm (chartAt (ℂ × ℂ) p x) ∈ region U p := by
  let e := chartAt (ℂ × ℂ) p
  change pair (pair.symm (e x)) ∈ e.target ∩ e.symm ⁻¹' U
  rw [pair.apply_symm_apply]
  exact ⟨e.map_source hp,show e.symm (e x) ∈ U from (e.left_inv hp).symm ▸ hx⟩

theorem fill_back (f : C(U,ℂ)) (hp : x ∈ (chartAt (ℂ × ℂ) p).source) (hx : x ∈ U) :
    Holomorphic.fill (region U p) (f.comp (back U p))
      (pair.symm (chartAt (ℂ × ℂ) p x)) = lift f x := by
  rw [lift_val f hx, Holomorphic.fill_apply _ ⟨_,into_region hp hx⟩]
  apply congrArg f
  apply Subtype.ext
  let e := chartAt (ℂ × ℂ) p
  change e.symm (pair (pair.symm (e x))) = x
  rw [pair.apply_symm_apply,e.left_inv hp]

end Functions

end
end ANNS.ChapterIV.JetTopology
