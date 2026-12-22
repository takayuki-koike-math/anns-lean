module

public import ANNS.ChapterIII.MarkedRouteOpen

/-! # ANNS III.2.71–72. From resolution above a set to resolution on a neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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

variable {A B C M H₁ : FiniteIdeal R} {D E N F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space}
open Nat (factorial factorial_succ factorial_pos)
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {K : Set R.space}
open OpenRestriction

theorem Route.proper (p : r.Unrestricted) : IsProperMap π.val.base := by
  induction r with
  | chart i => exact (show Over i ∅ from p).proper
  | blow b => exact b.over.proper
  | comp r s ih il =>
    obtain ⟨u,v⟩ := p
    exact (ih u).comp (il v)

theorem projected_pull [LocallyRingedSpace.IsOpenImmersion i.val] (B : Square i q π)
    (D : FiniteIdeal T) (n : ℕ) :
    q.val.base '' locus (D.pull B.lift).ideal n =
      i.val.base ⁻¹' (π.val.base '' locus D.ideal n) := by
  change q.val.base '' locus (extendIdeal B.lift D.ideal) n = _
  rw [locus_open]
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨B.lift.val.base y,hy,B.point y⟩
  rintro ⟨y,hy,e⟩
  obtain ⟨z,rfl⟩ := B.above (show π.val.base y ∈ range i.val.base from ⟨x,e.symm⟩)
  exact ⟨z,hy,(embedding i).injective ((B.point z).symm.trans e)⟩

theorem Clears.restrict (a : Clears A n K k) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] :
    Clears (A.pull i) n (i.val.base ⁻¹' K) k := by
  obtain ⟨T,π,r,D,p,f,g⟩ := a
  obtain ⟨L,q,B,s,u,t⟩ := Route.restrict p i
  refine ⟨L,q,s,_,u,t f,?_⟩
  rw [projected_pull,← preimage_compl]
  exact preimage_mono g

theorem Clears.near (g : IsComplexManifold R) (a : Clears A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧ Clears A n U k := by
  obtain ⟨T,π,r,D,p,f,v⟩ := a
  have h := analytic_closed (analytic_locus (r.manifold g) D.finite n)
  refine ⟨⟨_,((Route.proper p).isClosedMap _ h).isOpen_compl⟩,
    fun x hx y => v y hx,T,π,r,D,p,f,?_⟩
  exact fun x hx e => e hx

theorem Clears.on_open (g : IsComplexManifold R) (a : Clears A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧ Clears (A.pull (inclusion R U)) n univ k := by
  obtain ⟨U,hU,t⟩ := a.near g
  exact ⟨U,hU,(t.restrict _).mono (fun x _ => x.property)⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
