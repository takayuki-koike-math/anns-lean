module

public import ANNS.ChapterIII.SamuelNearCut

/-! # ANNS III.2.71–72. Passage to any smaller open set and to literal open restrictions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart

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

open SurfaceDescent.Curve SurfaceDescent OpenRestriction PointPrincipal
open Monomial Monomial.Separation Reduction Parallel
open MinimalAmbient
open scoped ENat
variable {A B : FiniteIdeal R} {D : FiniteIdeal T} {G : FiniteIdeal S}
variable {Γ : Comparisons R} {p₀ : A.carrierSpace ⟶ T}
variable {X Y : Set T.space} {K W : Set R.space} {M : Set S.space}
variable {i : S ⟶ R} {j : L ⟶ T} {c : T ⟶ R} {q : S ⟶ L} {l : L ⟶ R}
variable {α : S ⟶ R} {β : L ⟶ T} {O : LocRingSpC} {η : O ⟶ R}

theorem Near.mono (h : Near R K) (e : W ⊆ K) : Near R W := by
  obtain ⟨T,i,v,w,z⟩ := h
  exact ⟨T,i,v,e.trans w,z⟩

theorem Near.within_open (a : Near R K) (i : S ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (e : range i.val.base ⊆ K) :
    SheetCover.Resolves S (singular S) := by
  obtain ⟨T,p,h,w,L,f,n,g,s⟩ := a
  obtain ⟨j,u,_⟩ := sub_open i p (e.trans w)
  obtain ⟨N,v,m,_,t,k,_⟩ := smooth_steps j s g
  rw [SingularLocus.preimage_open] at t
  exact ⟨_,v,m,k,t⟩

theorem Near.ordinary (h : Near R K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      SheetCover.Resolves (R.restrict U) (singular (R.restrict U)) := by
  obtain ⟨T,i,v,w,s⟩ := h
  let U : Opens R.space := ⟨range i.val.base,v.base_open.isOpen_range⟩
  have a : Near R U := ⟨T,i,v,Subset.rfl,s⟩
  exact ⟨U,w,a.within_open (inclusion R U) (OpenLift.incl_range R U).le⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
