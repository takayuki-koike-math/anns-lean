module

public import ANNS.ChapterIII.IntersectionWeightedImage
public import ANNS.ChapterIII.IntersectionTransverseMap

/-! # ANNS III.2.143. Adding the contributions without double counting -/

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

variable {D : Weil.Divisor R} (hd : Weil.Effective D)
    (t : Transverse R Z (Weil.support D))

include hd t in
theorem weighted_component :
    ∃ I : Finset R.space, (∀ x, x ∈ I ↔ x ∈ P.val ∩ Weil.support D) ∧
      (term c h b r P).degree (lineOf h D) = ∑ x ∈ I, (weight D x : ℤ) := by
  simpa only [term_range] using (term c h b r P).weighted_range h hd
    (term_powers c h b r P hd t) (term_injective c h b r P t)

include c h b t in
theorem component_unique {Q : components R Z} (hp : x ∈ P.val) (hq : x ∈ Q.val)
    (hx : x ∈ Weil.support D) : P = Q := by
  have e := unique_prime (surface_hypersurface c h b)
    (t x ⟨P.property.1.2.2 hp,hx⟩).1 (P:=primeOf c h b P) (Q:=primeOf c h b Q)
    P.property.1.2.2 hp Q.property.1.2.2 hq
  exact Subtype.ext (congrArg (fun P : Weil.Component R => P.val) e)

include hd t in
theorem weighted :
    ∃ I : Finset R.space, (I : Set R.space) = Z ∩ Weil.support D ∧
      number c h b r (lineOf h D) = ∑ x ∈ I, (weight D x : ℤ) := by
  choose F hF he using fun P => weighted_component c h b r P hd t
  refine ⟨(indices c h).biUnion F,?_,?_⟩
  · ext x
    rw [Finset.mem_coe,Finset.mem_biUnion]
    constructor
    · rintro ⟨P,_,hx⟩
      have hm := (hF P x).mp hx
      exact ⟨P.property.1.2.2 hm.1,hm.2⟩
    rintro ⟨hx,hx'⟩
    obtain ⟨A,hA,ha⟩ := mem_sUnion.mp ((Components.cover (example_2_31_i h) c.analytic).ge hx)
    exact ⟨⟨A,hA⟩,mem_indices c h _,(hF _ x).mpr ⟨ha,hx'⟩⟩
  rw [number_eq,Finset.sum_biUnion]
  · exact Finset.sum_congr rfl fun P _ => he P
  intro P _ Q _ hne
  apply Finset.disjoint_left.mpr
  intro x hp hq
  exact hne (component_unique c h b P t ((hF P x).mp hp).1
    ((hF Q x).mp hq).1 ((hF P x).mp hp).2)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Intersection