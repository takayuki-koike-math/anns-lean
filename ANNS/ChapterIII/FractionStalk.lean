module

public import ANNS.ChapterIII.MeromorphicEquality
public import ANNS.ChapterIII.ExtendRegular

/-! # ANNS III.2.64. The stalk map to the total quotient ring and its inverse on manifolds -/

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

namespace Fractions

open LocalEquation
open scoped nonZeroDivisors

open TopCat

def valueCocone (R : LocRingSpC) (x : R.space) :
    Cocone ((OpenNhds.inclusion x).op ⋙ presheaf R) where
  pt := CommRingCat.of (Q R x)
  ι := { app := fun U ↦ CommRingCat.ofHom (atPoint R (U := U.unop.val) ⟨x,U.unop.property⟩)
         naturality := fun _ _ _ ↦ rfl }

def value (R : LocRingSpC) (x : R.space) : (presheaf R).stalk x →+* Q R x :=
  (colimit.desc _ (valueCocone R x)).hom

theorem value_germ (f : M R U) (hu : x ∈ U) :
    value R x ((presheaf R).germ U x hu f) = atPoint R (U := U) ⟨x,hu⟩ f :=
  colimit.ι_desc_apply (valueCocone R x) (op ⟨U,hu⟩) f

theorem value_injective (R : LocRingSpC) (x : R.space) : Function.Injective (value R x) := by
  intro a b
  obtain ⟨U,hu,f,rfl⟩ := (presheaf R).exists_germ_eq a
  obtain ⟨V,hv,g,rfl⟩ := (presheaf R).exists_germ_eq b
  rw [value_germ,value_germ]
  intro he
  obtain ⟨W,hw,i,j,he'⟩ := local_eq f g hu hv he
  rw [← (presheaf R).germ_res_apply (homOfLE i) x hw f,
    ← (presheaf R).germ_res_apply (homOfLE j) x hw g]
  exact congrArg ((presheaf R).germ W x hw) he'

def ExtendsRegular (R : LocRingSpC) (x : R.space) : Prop :=
  ∀ b : (LocalRing R x)⁰, ∃ (V : Opens R.space) (hv : x ∈ V) (t : Sections R.space V),
    Regular R t ∧ germAt R hv t = b.val

theorem value_surjective (h : ExtendsRegular R x) : Function.Surjective (value R x) := by
  intro u
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (LocalRing R x)⁰ u
  obtain ⟨U,hu,s,hs⟩ := R.space.presheaf.exists_germ_eq a
  obtain ⟨V,hv,t,ht,he'⟩ := h b
  let W := U ⊓ V
  have hw : x ∈ W := ⟨hu,hv⟩
  let f := incl R W (cut inf_le_left s) * ((liftUnit (ht.cut_section inf_le_right))⁻¹).val
  refine ⟨(presheaf R).germ W x hw f,?_⟩
  have hh : f * incl R W (cut inf_le_right t) = incl R W (cut inf_le_left s) := by
    dsimp only [f]
    rw [mul_assoc, show ((liftUnit (ht.cut_section (V := W) inf_le_right))⁻¹).val *
      incl R W (cut inf_le_right t) = 1 from (liftUnit (ht.cut_section (V := W) inf_le_right)).inv_val,
      mul_one]
  have ha := congrArg (atPoint R (U := W) ⟨x,hw⟩) hh
  rw [map_mul,atPoint_incl,atPoint_incl,image_cut,image_cut] at ha
  change atPoint R (U := W) ⟨x,hw⟩ f * embed _ (germAt R hv t) = embed _ (germAt R hu s) at ha
  rw [he',show germAt R hu s = a from hs] at ha
  rw [value_germ]
  exact (invertible_iff.mpr b.property).mul_left_inj.mp (ha.trans he.symm)

theorem extends_manifold (h : IsComplexManifold R) (x : R.space) : ExtendsRegular R x := by
  let := ((corollary_2_5 h).2 x).2.1
  exact fun b ↦ Principal.extend h (mem_nonZeroDivisors_iff_ne_zero.mp b.property)

def stalkEquiv (h : IsComplexManifold R) (x : R.space) :
    (presheaf R).stalk x ≃+* Q R x :=
  RingEquiv.ofBijective (value R x) ⟨value_injective R x,value_surjective (extends_manifold h x)⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
