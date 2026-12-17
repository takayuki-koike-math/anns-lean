module

public import ANNS.ChapterIII.ValueDescent
public import ANNS.ChapterIII.PatchTransition

/-! # ANNS III.2.1. Intrinsic local sections coincide with holomorphic functions -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open LocRingSpC Atlas

variable {R S : LocRingSpC} {x y : R.space}

namespace Reconstruction

variable (a : ∀ p : R.space, Patch R p)

abbrev localModels (p : R.space) := model (a p).V

abbrev inclusions (p : R.space) : localModels a p ⟶ R := (a p).i

theorem covers (z : R.space) : ∃ p, z ∈ range (inclusions a p).val.base :=
  ⟨z,(a z).center,(a z).atCenter⟩

include a in
theorem separated : SeparatedByValues R :=
  separated_of_cover (localModels a) (inclusions a) (covers a)
    (fun p ↦ separated_functions (domain (a p).V).functions)

theorem inclusion_regular (b : Patch R x) : (domain b.V).Regular (induced a) b.i.val.base := by
  intro v
  apply (regularAt_iff (induced_admits a b) (b.mem v)).mpr
  refine ⟨b.i.val.base.hom.continuous.continuousAt,?_⟩
  apply good_pi.mp
  exact (domain_val b.V v).congr (Eventually.of_forall fun w ↦ (b.chart_i w).symm)

theorem represents_iff {W : Opens R.space} {g : R.space → ℂ} :
    LocRingSpC.Represents (X := R) W g ↔ ∀ z ∈ W, (induced a).Good g z := by
  refine ⟨fun h z hz ↦ (a z).test h hz (a z).center_mem,?_⟩
  intro h
  apply SeparatedByValues.glue (separated a) (patchCover_le (localModels a) (inclusions a) W)
    (patchCover_all _ _ (covers a) W)
  intro p
  apply represents_image (a p).i
  apply (Atlas.represents (A := domain (a p).V)).mpr
  exact fun z hz ↦ (h _ hz).comp (inclusion_regular a (a p) z)

def asFunction (W : Opens R.space) : Sections R.space W →+* (induced a).Ring W where
  toFun s := ⟨fun z ↦ R.value z s,by
    let g (z : R.space) := if h : z ∈ W then R.value (U := W) ⟨z,h⟩ s else 0
    have he (z : W) : g z.val = R.value z s := dite_eq_left z.property
    exact (Atlas.mem_iff _ _ _).mpr ⟨g,(represents_iff a).mp
      ⟨s,fun z ↦ (he z).symm⟩,he⟩⟩
  map_one' := Subtype.ext (funext fun _ ↦ map_one _)
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero _)
  map_mul' _ _ := Subtype.ext (funext fun _ ↦ map_mul _ _ _)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add _ _ _)

theorem asFunction_apply (W : Opens R.space) (s : Sections R.space W) (z : W) :
    (asFunction a W s).val z = R.value z s := rfl

theorem asFunction_bijective (W : Opens R.space) : Function.Bijective (asFunction a W) := by
  refine ⟨fun s t h ↦ separated a fun z ↦ congrArg (fun f : (induced a).Ring W ↦ f.val z) h,?_⟩
  intro t
  obtain ⟨g,hg,he⟩ := (Atlas.mem_iff _ _ _).mp t.property
  obtain ⟨s,hs⟩ := (represents_iff a).mpr hg
  exact ⟨s,Subtype.ext <| funext fun z ↦ (hs z).trans (he z)⟩

end Reconstruction

end ANNS.ChapterIII.ComplexGeometry
