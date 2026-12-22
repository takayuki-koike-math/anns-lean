module

public import ANNS.ChapterIII.IntersectionSmoothPrime
public import ANNS.ChapterIII.IntersectionNumber
public import ANNS.ChapterIII.RegularSheetStalk

/-! # ANNS III.2.143. The stalk map from the surface along a regular branch is a local quotient -/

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

open Cartier.Pullback Cartier.Puncture Components
variable (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2)
    (r : Sources R Z) (P : components R Z)

abbrev toSurface (s : Source R Z) : s.smooth.chart.atlas.object ⟶ R :=
  s.smooth.chart.identification.hom ≫ s.arrow

theorem surj_source (s : Source R Z) (y : s.domain.space)
    (hy : s.project y ∈ Reduction.regularPart R Z) :
    Surjective (sharp (toSurface s) y) :=
  comp_surj (f:=s.smooth.chart.identification.hom) (g:=s.arrow) y
    (section_surj s.smooth.chart.identification.hom_inv_id y)
    (Source.sharp_regular (s.good_iff.mpr hy))

theorem ker_source (s : Source R Z) (y : s.domain.space) :
    (vanishing R Z).atPoint (s.project y) ≤ RingHom.ker (sharp (toSurface s) y) := by
  intro a ha
  change sharp (s.smooth.chart.identification.hom ≫ (s.map ≫ (vanishing R Z).inclusionMap)) y a = 0
  rw [sharp_comp,RingHom.comp_apply,sharp_comp,RingHom.comp_apply]
  have he : sharp (vanishing R Z).inclusionMap (s.map.val.base y) a = 0 :=
    RingHom.mem_ker.mp (((vanishing R Z).germRestrict_ker (s.map.val.base y)).ge ha)
  exact (congrArg (sharp s.smooth.chart.identification.hom y)
    ((congrArg (sharp s.map y) he).trans (map_zero _))).trans (map_zero _)

theorem surface_hypersurface (c : Curve R Z) (h : IsComplexManifold R) (b : PureDim R 2) :
    Hypersurface R Z :=
  ⟨h,c.analytic,codimension_one b c⟩

theorem smooth_term {y : (term c h b r P).Y}
    (hy : (term c h b r P).toFun y ∈ Reduction.regularPart R Z) :
    (r P).project y ∈ Reduction.regularPart R P.val :=
  smooth_prime (surface_hypersurface c h b) hy (P:=primeOf c h b P) P.property.1.2.2
    ((r P).image P.property.1.1 |>.le <| mem_range_self y)

theorem surj_term (y : (term c h b r P).Y)
    (hy : (term c h b r P).toFun y ∈ Reduction.regularPart R Z) :
    Surjective (sharp (term c h b r P).map y) :=
  surj_source (r P) y (smooth_term c h b r P hy)

theorem ker_term (y : (term c h b r P).Y) :
    (vanishing R Z).atPoint ((term c h b r P).toFun y) ≤
      RingHom.ker (sharp (term c h b r P).map y) :=
  (Branches.germ_antitone _ (Branches.set_le.mpr (Eventually.of_forall
    fun _ => fun hx => P.property.1.2.2 hx))).trans (ker_source (r P) y)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection