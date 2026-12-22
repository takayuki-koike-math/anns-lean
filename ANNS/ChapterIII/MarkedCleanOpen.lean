module

public import ANNS.ChapterIII.MarkedClean

/-! # ANNS III.2.71–72. Shrinking while preserving the terminal simple crossing condition -/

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
open SurfaceDescent
variable {K : Set R.space} {P : FiniteIdeal S}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
variable {W₀ Z₀ : Set R.space} {A' : FiniteIdeal R}
attribute [local instance] Patch.immersion
open Dimension
variable {δ : Dimension.Value}

namespace Clean

theorem restrict (v : Clean h Z A n K k)
    (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val] :
    Clean (OpenRestriction.manifold i h) (i.val.base ⁻¹' Z) (A.pull i) n (i.val.base ⁻¹' K) k := by
  obtain ⟨T,π,r,D,p,t,w,z⟩ := v
  obtain ⟨L,q,Y,s,d,e,a⟩ := Route.restrict_product h p i
  refine ⟨L,q,s,_,d,a t,?_,?_⟩
  · rw [Route.boundary_square Y e]
    exact OpenRestriction.simple Y.lift w
  rw [projected_pull,← preimage_compl]
  exact preimage_mono z

theorem smaller (i : T ⟶ R) (j : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] [LocallyRingedSpace.IsOpenImmersion j.val]
    (a : Clean (OpenRestriction.manifold i h) (i.val.base ⁻¹' Z) (A.pull i) n univ k)
    (u : range j.val.base ⊆ range i.val.base) :
    Clean (OpenRestriction.manifold j h) (j.val.base ⁻¹' Z) (A.pull j) n univ k := by
  obtain ⟨b,hb,e⟩ := sub_open _ _ u
  subst j
  have t := a.restrict b
  rw [preimage_univ] at t
  rw [FiniteIdeal.pull_comp]
  exact t

theorem on_open (v : Clean h Z A n K k) :
    ∃ U : Opens R.space, K ⊆ U ∧
      Clean (OpenRestriction.manifold (inclusion R U) h) ((inclusion R U).val.base ⁻¹' Z)
        (A.pull (inclusion R U)) n univ k := by
  obtain ⟨T,π,r,D,p,t,w,z⟩ := v
  have c := analytic_closed (analytic_locus (r.manifold h) D.finite n)
  let U : Opens R.space := ⟨_,((Route.proper p).isClosedMap _ c).isOpen_compl⟩
  obtain ⟨L,q,Y,s,d,e,a⟩ := Route.restrict_product h p (inclusion R U)
  refine ⟨U,fun _ hx y => z y hx,L,q,s,_,d,a t,?_,?_⟩
  · rw [Route.boundary_square Y e]
    exact OpenRestriction.simple Y.lift w
  rw [projected_pull]
  exact fun x hx => (x.property hx).elim

theorem near (v : Clean h Z A n K k) : CleanNear h Z A n K := by
  obtain ⟨U,hU,w⟩ := v.on_open
  exact ⟨U,k,hU,w⟩

end Clean

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
