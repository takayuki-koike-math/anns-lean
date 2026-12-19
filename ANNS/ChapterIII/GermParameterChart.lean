module

public import ANNS.ChapterIII.TransverseSlices

/-! # ANNS III.2.99. The stalk at a point in an arbitrary chart and the germ of a local equation -/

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

namespace Integration

open Reduction Modification Resolution Dimension LocRingSpC
attribute [local instance] OpenLift.incl_open
open scoped ENat

variable {p q : ℕ} {S : LocRingSpC} {π : T ⟶ R}

open Source
open scoped ComplexOrder

variable (h : IsComplexManifold R) (a : h.chart.atlas.Pure n)
    (C : Centers h a) (K : CompactExhaustion R.space)

open Slicing Atlas.Paired MeasureTheory DivisorCurrent
open Weil (Component Divisor meeting on_compact)

namespace Lelong

open Atlas VanishingOrder Along LocalEquation
open Oka (HolGerm)

abbrev domain (q : R.space) : Opens (H n) := ⟨(a.coord q).target,(a.coord q).open_target⟩

def param (q : R.space) : model (domain h a q) ⟶ R :=
  Atlas.morphism (ChartModel.param_regular (a.admitted q)) ≫ h.chart.identification.hom

theorem param_apply (q : R.space) (z : domain h a q) :
    (param h a q).val.base z = (a.coord q).symm z.val := rfl

instance param_open (q : R.space) :
    LocallyRingedSpace.IsOpenImmersion (param h a q).val := by
  have := ChartModel.param_open (a.admitted q)
  change LocallyRingedSpace.IsOpenImmersion
    ((Atlas.morphism (ChartModel.param_regular (a.admitted q))).val ≫ (LocRingSpC.forget.mapIso h.chart.identification).hom)
  infer_instance

variable {h a} {q : R.space}

theorem in_param (z : domain h a q) (hx : (param h a q).val.base z ∈ U)
    (s : Sections R.space U) (f : R.space → ℂ) (he : ∀ p : U,R.value p s = f p.val) :
    ∃ ha : AnalyticAt ℂ (f ∘ (a.coord q).symm) z.val,
      ((openStalk (param h a q) z).trans (center z))
        (germAt R hx s) = Oka.germAt (f ∘ (a.coord q).symm) z.val ha := by
  let i := param h a q
  let W := (Opens.map i.val.base).obj U
  let t : Sections (model (domain h a q)).space W := i.val.c.app (op U) s
  have ht : z ∈ W := hx
  have hu : Euclidean.extend W t =ᶠ[𝓝 z.val] f ∘ (a.coord q).symm := by
    filter_upwards [(domain h a q).isOpen.mem_nhds z.property,
      ((a.coord q).continuousAt_symm z.property).preimage_mem_nhds (U.isOpen.mem_nhds hx)]
      with y hy hu
    let w : domain h a q := ⟨y,hy⟩
    exact (Euclidean.value (show w ∈ W from hu) t).trans
      ((LocRingSpC.remark_3_95 i (V := U) ⟨w,hu⟩ s).trans (he ⟨_,hu⟩))
  refine ⟨(Euclidean.analytic ht t).congr hu,?_⟩
  have hh : openStalk i z (germAt R hx s) = germAt (model (domain h a q)) ht t :=
    PresheafedSpace.stalkMap_germ_apply i.val.toHom U z hx s
  rw [RingEquiv.trans_apply,hh,Euclidean.atPoint ht t]
  exact (Oka.germAt_eq_iff _ _).mpr hu

end Lelong

end Integration

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
