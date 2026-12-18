module

public import ANNS.ChapterIII.QuotientFunctions
public import ANNS.ChapterIII.NilradicalSheaf

/-! # ANNS III.2.45. Continuity of the values of sections and uniqueness on the reduction -/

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

namespace ReducedFunctions

open Oka Oka.Stein

def eval (s : Sections R.space U) (p : R.space) : ℂ :=
  if hp : p ∈ U then R.value ⟨p,hp⟩ s else 0

theorem continuous_in_chart (K : DefiningIdeal (model D)) (i : K.object ⟶ R)
    [hi : LocallyRingedSpace.IsOpenImmersion i.val] (s : Sections R.space U)
    (p : K.base) (hp : i.val.base p ∈ U) : ContinuousAt (eval (R := R) s) (i.val.base p) := by
  let W := (Opens.map i.val.base).obj U
  obtain ⟨g,hg,he⟩ := represents K p W hp (i.val.c.app (op U) s)
  have hh : g ∘ coordinates K =ᶠ[𝓝 p] (eval (R := R) s) ∘ i.val.base := by
    filter_upwards [he,W.isOpen.mem_nhds hp] with z hz hw
    simp only [Function.comp_apply,eval,dite_eq_left (show i.val.base z ∈ U from hw)]
    exact (hz hw).symm.trans (LocRingSpC.remark_3_95 i (V := U) ⟨z,hw⟩ s)
  have ht : ContinuousAt (eval (R := R) s ∘ i.val.base) p :=
    (hg.continuousAt.comp (coordinate_embedding K).continuous.continuousAt).congr hh
  have hm : Filter.map i.val.base (𝓝 p) = 𝓝 (i.val.base p) := hi.base_open.map_nhds_eq p
  change Tendsto _ _ _
  rw [← hm,tendsto_map'_iff]
  exact ht

theorem continuous_value (h : IsComplexSpace R) (s : Sections R.space U) :
    Continuous (fun x : U ↦ R.value x s) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  let P := h.patch x.val
  have hc : ContinuousAt (eval (R := R) s) x.val := by
    rw [← P.atCenter]
    exact continuous_in_chart P.ideal P.i s P.center (by rw [P.atCenter]; exact x.property)
  exact (hc.comp continuous_subtypeVal.continuousAt).congr
    (Eventually.of_forall fun y ↦ dite_eq_left y.property)

theorem ext (h : IsComplexSpace R) (hr : Reduced R) {s t : Sections R.space U}
    (he : ∀ p : U, R.value p s = R.value p t) : s = t := by
  have hh : s - t ∈ (Reduction.nil R).onOpen U :=
    (Reduction.nil_values h _).mpr fun p ↦ by rw [map_sub,he,sub_self]
  apply TopCat.Presheaf.section_ext R.space.sheaf U
  intro p hp
  have := hr p
  have hz := isNilpotent_iff_eq_zero.mp ((Reduction.sections _).mp hh ⟨p,hp⟩)
  rw [map_sub,sub_eq_zero] at hz
  exact hz

end ReducedFunctions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
