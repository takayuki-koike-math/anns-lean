module

public import ANNS.ChapterIII.MarkedCleanCompose

/-! # ANNS III.2.71–72. On compact sets a terminal SNC support recovers the labelled boundary without extra blowups -/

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
open OpenRestriction
open Dimension
variable {δ : Dimension.Value}

theorem Resolves.clean (v : Resolves h A n K k) :
    Clean h.manifold (selected D Finset.univ) A n K k := by
  obtain ⟨T,π,r,B,σ,_,F,f,p,t,w,z⟩ := v
  exact ⟨T,π,r,B,p,t,w.simple,z⟩

theorem Near.clean (v : Near h A n K) :
    CleanNear h.manifold (selected D Finset.univ) A n K := by
  obtain ⟨U,k,hU,a⟩ := v
  exact ⟨U,k,hU,a.clean⟩

theorem of_clean (h : Boundary D) (hc : IsCompact K)
    (v : Clean h.manifold W A n K k) (b : selected D Finset.univ ⊆ W) :
    ∃ U : Opens R.space, K ⊆ U ∧
      Resolves (h.restrict (inclusion R U)) (A.pull (inclusion R U)) n univ k := by
  obtain ⟨T,π,r,B,p,t,g,z⟩ := v
  obtain ⟨V,σ,hσ,c,hV,y⟩ := Divisorial.window g.1.1 ((Route.proper p).isCompact_preimage hc)
  have hb := analytic_closed (analytic_locus (r.manifold h.manifold) B.finite n)
  let U : Opens R.space := ⟨_,((Route.proper p).isClosedMap _
    (V.isOpen.isClosed_compl.union hb)).isOpen_compl⟩
  have hU : K ⊆ U := by
    rintro _ hx ⟨u,hv,rfl⟩
    exact hv.elim (fun e => e (hV hx)) (fun e => z ⟨_,e,rfl⟩ hx)
  obtain ⟨L,q,Y,s,d,e,a⟩ := Route.restrict_product h.manifold p (inclusion R U)
  have hv : range Y.lift.val.base ⊆ (V : Set T.space) := by
    rintro _ ⟨l,rfl⟩
    by_contra hn
    exact (q.val.base l).property ⟨_,Or.inl hn,Y.point l⟩
  have hw : r.boundary h.manifold (selected D Finset.univ) ⊆ r.boundary h.manifold W :=
    union_subset_union (preimage_mono b) subset_rfl
  refine ⟨U,hU,L,q,s,_,σ,hσ,_,_,d,a t,compatible_square r h g hw y Y hv e,?_⟩
  rw [projected_pull]
  rintro x ⟨l,hl,he⟩ _
  exact x.property ⟨_,Or.inr hl,he⟩

theorem geometric_iff (h : Boundary D) (hc : IsCompact K) :
    Near h A n K ↔ CleanNear h.manifold (selected D Finset.univ) A n K := by
  refine ⟨Near.clean,?_⟩
  rintro ⟨U,k,v,t⟩
  let j := inclusion R U
  have e : K ⊆ range j.val.base := by rw [OpenLift.incl_range]; exact v
  obtain ⟨V,b,z⟩ := of_clean (h.restrict j) (compact_preimage_open j e hc)
    (t.mono (subset_univ _)) subset_rfl
  exact Near.descend j e ⟨V,k,b,z⟩


end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
