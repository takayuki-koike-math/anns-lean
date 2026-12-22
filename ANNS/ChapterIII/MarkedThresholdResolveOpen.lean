module

public import ANNS.ChapterIII.MarkedThresholdResolves

/-! # ANNS III.2.71–72. Restricting a resolution together with all its exceptional factors -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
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

open SurfaceDescent Monomial
namespace Threshold
variable {D : ι → Set R.space} {C : Finset ι} {u : ι → ℕ} {i : ι}
    {A : FiniteIdeal R} {E : Faces ι}
variable [Fintype ι]
variable {F : σ → Set T.space} [Fintype σ]
variable {τ : Type} {G : τ → Set S.space} [Fintype τ]
    {h : Boundary D} {f : Boundary F} {g : Boundary G}
variable {K : Set R.space} {B : FiniteIdeal T} {r : Route π k}
variable {j : S ⟶ R} {q : L ⟶ S} {W : Set R.space}
variable {s : Route ρ d} {A' : FiniteIdeal R} {B' : FiniteIdeal T}

theorem Resolves.restrict (v : Resolves h A m K k)
    (j : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion j.val] :
    Resolves (h.restrict j) (A.pull j) m (j.val.base ⁻¹' K) k := by
  obtain ⟨T,π,r,B,σ,_,F,f,p,t,w,z⟩ := v
  obtain ⟨L,q,Y,s,d,e,a⟩ := Route.restrict_product h.manifold p j
  refine ⟨L,q,s,_,σ,_,_,_,d,a t,w.restrict Y e,?_⟩
  rw [projected_pull,← preimage_compl]
  exact preimage_mono z

theorem Resolves.on_open (a : Resolves h A m K k) :
    ∃ U : Opens R.space, K ⊆ U ∧
      Resolves (h.restrict (inclusion R U)) (A.pull (inclusion R U)) m univ k := by
  obtain ⟨T,π,r,B,σ,_,F,f,p,t,w,z⟩ := a
  have hB := analytic_closed (analytic_locus (r.manifold h.manifold) B.finite m)
  let U : Opens R.space := ⟨_,((Route.proper p).isClosedMap _ hB).isOpen_compl⟩
  obtain ⟨L,q,Y,s,d,e,a⟩ := Route.restrict_product h.manifold p (inclusion R U)
  refine ⟨U,fun _ hx y => z y hx,L,q,s,_,σ,_,_,_,d,a t,w.restrict Y e,?_⟩
  rw [projected_pull]
  exact fun x hx => (x.property hx).elim



end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
