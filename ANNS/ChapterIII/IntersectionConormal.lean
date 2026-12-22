module

public import ANNS.ChapterIII.IntersectionWeight
public import ANNS.ChapterIII.IntersectionPullPowers

/-! # ANNS III.2.143. Transversality in the cotangent space and Nakayama's lemma -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}

open Integration CurveIndex
variable {T S : LocRingSpC} {Z : Set R.space}

open IsLocalRing AnalyticGeometry.Codimension Principal
variable {x : R.space}

open Cartier.Pullback

/-- At each intersection point both germs are smooth and their conormal
spaces span the cotangent space. The last condition is written modulo m². -/
def Transverse (R : LocRingSpC) (Z W : Set R.space) : Prop :=
  ∀ x ∈ Z ∩ W, x ∈ Reduction.regularPart R Z ∧ x ∈ Reduction.regularPart R W ∧
    maximalIdeal (LocalRing R x) ≤
      ((vanishing R Z).atPoint x ⊔ (vanishing R W).atPoint x) ⊔ maximalIdeal (LocalRing R x) ^ 2

variable {W : Set R.space} (h : IsComplexManifold R)

include h in
theorem Transverse.span (t : Transverse R Z W) (hx : x ∈ Z ∩ W) :
    maximalIdeal (LocalRing R x) ≤
      (vanishing R Z).atPoint x ⊔ (vanishing R W).atPoint x := by
  let _ := ((corollary_2_5 h).2 x).1
  let S := LocalRing R x
  apply Submodule.le_of_le_smul_of_le_jacobson (I:=maximalIdeal S)
    (IsNoetherian.noetherian _) (by rw [← Ideal.jacobson_bot];exact maximalIdeal_le_jacobson _)
  have h₀ := (t x hx).2.2
  rw [sq] at h₀
  exact h₀

include h in
theorem Transverse.slice (t : Transverse R Z W) (ha : AnalyticSubset R W) (f : T ⟶ R)
    (y : T.space) (hx : f.val.base y ∈ Z ∩ W)
    (hf : Surjective (sharp f y))
    (hk : (vanishing R Z).atPoint (f.val.base y) ≤ RingHom.ker (sharp f y)) :
    Ideal.map (sharp f y) ((vanishing R W).atPoint (f.val.base y)) =
      maximalIdeal (LocalRing T y) := by
  rw [← map_maximalIdeal_of_surjective (sharp f y) hf]
  refine le_antisymm (Ideal.map_mono (le_maximalIdeal
    ((vanishing R W).mem_support.mp ((support_vanishing ha).ge hx.2)))) ?_
  have hl := Ideal.map_mono (f:=sharp f y) (t.span h hx)
  rw [Ideal.map_sup] at hl
  have h₀ : Ideal.map (sharp f y) ((vanishing R Z).atPoint (f.val.base y)) = ⊥ :=
    le_bot_iff.mp (Ideal.map_le_iff_le_comap.mpr hk)
  rwa [h₀,bot_sup_eq] at hl

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection