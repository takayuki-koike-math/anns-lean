module

public import ANNS.ChapterIII.MarkedContactSpace

/-! # ANNS III.2.71–72. Exact order comparison on the strict transform after every ambient admissible sequence -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2150000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {Δ : Opens (H n)}
    {x : R.space} {y : T.space} {U V : Opens R.space}

open ANNS.ChapterIII.Coherence
variable {I : DefiningIdeal R}

open Atlas ChartModel
variable {Z : Set R.space} {r : ℕ}

open AnalyticGeometry.Codimension Crossings

open StrictBlowup
open RegularCenter
open Along
attribute [local instance] IdentityGluing.Square.immersion
variable {π : T ⟶ R} {ρ : S ⟶ T}
variable {J F : DefiningIdeal R} {d k : ℕ} {ι σ : Type}

open SurfaceDescent.Curve
open scoped ENat
variable {p : Ω}

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)

namespace Route.Follow

/-- Restricting the transformed coefficient ideal to the transformed
hypersurface detects the full ambient order. The successive fields need
not be chosen compatibly between two different charts. -/
theorem coefficient_test (h : IsComplexManifold R) (w : SimpleEquation M)
    (p : r.Follow M 1 N) (f : r.Follow A (n+1) D)
    (v : r.Follow (A.coefficient h n) (factorial (n+1)) E) (y : N.ideal.base) :
    y ∈ locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) ↔
      y.val ∈ locus D.ideal (n+1) := by
  induction n generalizing A D E with
  | zero =>
    have eq : E = D := Route.Follow.unique (A := A) (n := 1) v f
    subst E
    change y ∈ locus (extendIdeal N.ideal.inclusionMap D.ideal) 1 ↔
      y.val ∈ locus D.ideal 1
    rw [locus_one,locus_one,extend_support]
    rfl
  | succ n ih =>
    obtain ⟨D',f',he,t⟩ := p.successive h f w
    obtain ⟨E',v',_,_⟩ := FiniteIdeal.coefficient_follow h f'
    rw [FiniteIdeal.coefficient,factorial_succ (n+1)] at v
    have eq := v.unique (f.mix v')
    subst E
    have K := r.manifold h
    have hm := (p.simple h w).1.manifold K
    rw [factorial_succ (n+1),FiniteIdeal.pull_mix,
      FiniteIdeal.locus_mix hm (Nat.succ_pos _) (factorial_pos _),mem_inter_iff,
      ih f' v',transverse_iff K t he (Nat.succ_pos _) y]

theorem coefficient_on (h : IsComplexManifold R) (w : SimpleEquation M)
    (p : r.Follow M 1 N) (f : r.Follow A (n+1) D)
    (v : r.Follow (A.coefficient h n) (factorial (n+1)) E) :
    locus (E.pull N.ideal.inclusionMap).ideal (factorial (n+1)) =
      N.ideal.inclusionMap.val.base ⁻¹' locus D.ideal (n+1) :=
  Set.ext (p.coefficient_test h w f v)

end Route.Follow

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
