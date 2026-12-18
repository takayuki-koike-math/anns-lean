module

public import ANNS.ChapterIII.RegularGermLocus
public import ANNS.ChapterIII.HolomorphicUnitImage

/-! # ANNS III.2.67. Meromorphic units extend, and the locus of holomorphic unit germs is open -/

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

open QuotientCoherence

theorem extends_units (h : ExtendsRegular R x) (u : (Q R x)ˣ) :
    ∃ (W : Opens R.space) (hw : x ∈ W) (f : (M R W)ˣ), atUnit R ⟨x,hw⟩ f = u := by
  obtain ⟨⟨a,b⟩,he⟩ := IsLocalization.surj (LocalRing R x)⁰ u.val
  have ha : a ∈ (LocalRing R x)⁰ := (unit_numerator he b.property).mp u.isUnit
  obtain ⟨U,hu,s,hs,es⟩ := h ⟨a,ha⟩
  obtain ⟨V,hv,t,ht,et⟩ := h b
  refine ⟨U ⊓ V,⟨hu,hv⟩,resUnit inf_le_left (liftUnit hs) / resUnit inf_le_right (liftUnit ht),?_⟩
  rw [map_div,atUnit_res,atUnit_res,at_lift,at_lift,div_eq_iff_eq_mul]
  apply Units.ext
  change embed _ (germAt R hu s) = u.val * embed _ (germAt R hv t)
  rw [et,show germAt R hu s = a from es]
  exact he.symm

theorem hol_near {s : M R U} (hx : x ∈ U)
    (h : atPoint R (U := U) ⟨x,hx⟩ s ∈ Set.range (embed _)) :
    ∃ (V : Opens R.space) (_ : x ∈ V) (i : V ≤ U), Holomorphic (res i s) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨V,hv,t,ht⟩ := R.space.presheaf.exists_germ_eq a
  have e : atPoint R (U := V) ⟨x,hv⟩ (incl R V t) = atPoint R (U := U) ⟨x,hx⟩ s :=
    (congrArg (embed _) ht).trans ha
  obtain ⟨W,hw,j,i,he⟩ := local_eq _ _ hv hx e
  exact ⟨W,hw,i,cut j t,(incl_cut _ _).symm.trans he⟩

theorem unit_near {f : (M R U)ˣ} (hx : x ∈ U)
    (h : atUnit R (U := U) ⟨x,hx⟩ f ∈ (unitMap _).range) :
    ∃ (V : Opens R.space) (_ : x ∈ V) (i : V ≤ U), resUnit i f ∈ (holUnits R V).range := by
  rw [unitMap_iff,← map_inv] at h
  obtain ⟨V,hv,i,hf⟩ := hol_near (s := f.val) hx h.1
  obtain ⟨W,hw,j,hg⟩ := hol_near (s := (f⁻¹).val) hx h.2
  refine ⟨V ⊓ W,⟨hv,hw⟩,inf_le_left.trans i,(holUnits_iff _).mpr ?_⟩
  rw [← map_inv]
  exact ⟨holomorphic_cut inf_le_left hf,holomorphic_cut inf_le_right hg⟩

end Fractions

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
