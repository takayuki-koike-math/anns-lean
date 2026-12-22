module

public import ANNS.ChapterIII.MonomialParameterChart

/-! # ANNS III.2.71–72. Recovering an arbitrary coordinate intersection from its ideal of germs. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC}
open Modification Cartier Cartier.Pullback LocalEquation Crossings Components
open IdentityGluing.OpenRestriction PointPrincipal
open scoped ENat
attribute [local instance] OpenLift.incl_open
variable {π : T ⟶ R} {ρ : S ⟶ T} {i : T ⟶ R}
    {W Z E G : Set R.space} {A : Set T.space} {x : R.space} {y : T.space}
    {n m k : ℕ} {I : DefiningIdeal R}
open PointBlowup ANNS.ChapterIII.ComplexTangent
open Atlas.ChartModel
variable {X : Type} [TopologicalSpace X] {M : Atlas X} {p : X}
    {B C : Set X}
open IsLocalRing LocalCoordinates
open Branches ANNS.ChapterIII.Biholomorphic
open QuotientCoherence (germAt)
variable {a b : LocalRing M.object p}
open SurfaceDescent SurfaceDescent.Curve
variable {t : Fin (n+1) → LocalRing M.object p}

theorem zero_coordinates (h : IsComplexSpace M.object) (c : Center M p n)
    (l : Fin k → Fin (n+1)) :
    zeroGerm h (Ideal.span (range (coordinate c ∘ l))) =
      setGerm M.object p {z | ∀ j, c.e z (l j) = 0} := by
  let f : Fin k → Sections M.object.space (window c) := fun j => sectionCoord c (l j)
  have e : Ideal.span (range (coordinate c ∘ l)) =
      generatedAt (R := M.object) f (show p ∈ window c from c.mem) := by
    apply congrArg Ideal.span
    apply congrArg Set.range
    exact funext fun i => SurfaceDescent.represent c (l i)
  rw [e,zeroGerm_eq,setGerm_eq]
  filter_upwards [(window c).isOpen.mem_nhds (show p ∈ window c from c.mem)] with z hz
  rw [zeros_iff _ hz]
  change (∀ i, M.object.value (U := window c) ⟨z,hz⟩ (sectionCoord c (l i)) = 0) ↔ _
  apply forall_congr'
  intro i
  rw [Atlas.value]
  rfl

theorem coordinate_intersection (h : IsComplexSpace M.object) (c : Center M p n)
    (l : Fin k → Fin (n+1))
    (a : AnalyticSubset M.object B)
    (e : (vanishing M.object B).atPoint p = Ideal.span (range (coordinate c ∘ l))) :
    ∀ᶠ z in 𝓝 p, z ∈ B ↔ ∀ j, c.e z (l j) = 0 := by
  suffices v : setGerm M.object p B = setGerm M.object p {z | ∀ j, c.e z (l j) = 0} from
    setGerm_eq.mp v
  rw [← zero_coordinates h c,← e,← germIdeal_eq,zero_germ_inverse h (analytic_germ a _)]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Monomial.Parameters
