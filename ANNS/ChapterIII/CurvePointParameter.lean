module

public import ANNS.ChapterIII.CurveRadialOrder
public import ANNS.ChapterIII.DomainFunctions
public import ANNS.ChapterIII.ChartEmbedding

/-! # ANNS v1.2 p.517, III.2.178. Reading stalks in the atlas of the given curve -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5600
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 250000

open Set Filter ANNS.ChapterIII
open scoped Topology Classical ENat
namespace ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder

open ComplexTangent VanishingOrder


open TopologicalSpace CategoryTheory AlgebraicGeometry Opposite
open ANNS.ChapterII ANNS.ChapterII.Ringed ANNS.ChapterII.SheafModules
open Atlas AnalyticGeometry LocalCoordinates
open QuotientCoherence (germAt)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} (b : A.Pure 1)
    {i x : X} {U : Opens X}

open scoped Weierstrass

abbrev rangeChart (j : X) : Opens (H 1) := ChartModel.target ⟨1,b.coord j⟩

abbrev chartParam (j : X) : model (rangeChart b j) ⟶ A.object :=
  Atlas.morphism (ChartModel.param_regular (b.admitted j))

local instance param_open (j : X) :
    LocallyRingedSpace.IsOpenImmersion (chartParam b j).val :=
  ChartModel.param_open (b.admitted j)

/-- Use the original atlas and the center of the chosen coordinate, without
any assumption that the coordinate already sends the point to zero. -/
theorem parameter_germ (z : rangeChart b i)
    (hx : (chartParam b i).val.base z ∈ U) (s : A.Ring U) (f : X → ℂ)
    (he : ∀ p : U, s.val p = f p.val) :
    ∃ ha : AnalyticAt ℂ (f ∘ (b.coord i).symm) z.val,
      ((openStalk (chartParam b i) z).trans (center z))
        (germAt A.object hx s) = Oka.germAt (f ∘ (b.coord i).symm) z.val ha := by
  let j := chartParam b i
  let W := (Opens.map j.val.base).obj U
  let t : Sections (model (rangeChart b i)).space W := j.val.c.app (op U) s
  have ht : z ∈ W := hx
  have hu : Euclidean.extend W t =ᶠ[𝓝 z.val] f ∘ (b.coord i).symm := by
    filter_upwards [(rangeChart b i).isOpen.mem_nhds z.property,
      ((b.coord i).continuousAt_symm z.property).preimage_mem_nhds (U.isOpen.mem_nhds hx)]
      with y hy h
    let w : rangeChart b i := ⟨y,hy⟩
    refine (Euclidean.value (show w ∈ W from h) t).trans ?_
    refine (LocRingSpC.remark_3_95 j (V:=U) ⟨w,h⟩ s).trans ?_
    exact (Atlas.value s ⟨_,h⟩).trans (he ⟨_,h⟩)
  refine ⟨(Euclidean.analytic ht t).congr hu,?_⟩
  have h : openStalk j z (germAt A.object hx s) =
      germAt (model (rangeChart b i)) ht t :=
    PresheafedSpace.stalkMap_germ_apply j.val.toHom U z hx s
  rw [RingEquiv.trans_apply,h,Euclidean.atPoint ht t]
  exact (Oka.germAt_eq_iff _ _).mpr hu

theorem parameter_order (z : rangeChart b i)
    (hx : (chartParam b i).val.base z ∈ U) (s : A.Ring U) (f : X → ℂ)
    (he : ∀ p : U, s.val p = f p.val) :
    pointOrder (germAt A.object hx s) =
      analyticOrderAt ((f ∘ (b.coord i).symm) ∘ scalarLine z.val) 0 := by
  obtain ⟨ha,hh⟩ := parameter_germ b z hx s f he
  rw [← pointOrder_equiv ((openStalk (chartParam b i) z).trans (center z)),hh,at_center]

end ANNS.ChapterIII.ComplexGeometry.CurveLocalOrder
