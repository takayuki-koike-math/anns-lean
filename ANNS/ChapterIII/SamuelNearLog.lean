module

public import ANNS.ChapterIII.SamuelNearWindow
public import ANNS.ChapterIII.ResolutionOpenLog
public import ANNS.ChapterIII.IdentityLocalResolution

/-! # ANNS III.2.71–72. Finite log resolution on a neighborhood and extension across regular points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 948000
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

/-- A finite log resolution of the reduced singular ideal. -/
def HasLog (R : LocRingSpC) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R), LogResolution (singularIdeal R) π

/-- A single open neighborhood of the whole specified set carries the resolution. -/
def LogNear (R : LocRingSpC) (K : Set R.space) : Prop :=
  ∃ (T : LocRingSpC) (i : T ⟶ R), LocallyRingedSpace.IsOpenImmersion i.val ∧
    K ⊆ range i.val.base ∧ HasLog T

theorem HasLog.pull (a : HasLog R) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] : HasLog T := by
  obtain ⟨S,π,b⟩ := a
  obtain ⟨L,ρ,c,_⟩ := OpenRestriction.log i b
  rw [singular_ideal_pull] at c
  exact ⟨L,ρ,c⟩

theorem HasLog.extend (a : HasLog T) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val]
    (h : IsComplexSpace R) (hr : Reduced R) (b : singular R ⊆ range i.val.base) :
    HasLog R := by
  obtain ⟨S,π,c⟩ := a
  obtain ⟨L,ρ,d,_⟩ := extend_singular_resolution i h hr b c
  exact ⟨L,ρ,d⟩

theorem HasLog.finite (a : HasLog R) (h : IsComplexSpace R) (hr : Reduced R) :
    FiniteResolution R := by
  obtain ⟨S,π,b⟩ := a
  exact Marked.finite_of_log h hr b

theorem LogNear.pull (a : LogNear R K) (i : T ⟶ R)
    [LocallyRingedSpace.IsOpenImmersion i.val] (u : range i.val.base ⊆ K) :
    HasLog T := by
  obtain ⟨S,j,hj,w,b⟩ := a
  obtain ⟨v,hv,_⟩ := sub_open i j (u.trans w)
  exact b.pull v

theorem LogNear.open_part (a : LogNear T (π.val.base ⁻¹' K))
    [LocallyRingedSpace.IsOpenImmersion π.val] (w : K ⊆ range π.val.base) :
    LogNear R K := by
  obtain ⟨S,v,h,k,t⟩ := a
  refine ⟨S,v ≫ π,comp_open _ _,?_,t⟩
  intro x hx
  obtain ⟨y,rfl⟩ := w hx
  obtain ⟨z,rfl⟩ := k hx
  exact ⟨z,rfl⟩

theorem LogNear.ordinary (a : LogNear R K) :
    ∃ U : Opens R.space, K ⊆ U ∧ HasLog (R.restrict U) := by
  obtain ⟨T,i,v,w,s⟩ := a
  let U : Opens R.space := ⟨range i.val.base,v.base_open.isOpen_range⟩
  have b : LogNear R U := ⟨T,i,v,Subset.rfl,s⟩
  exact ⟨U,w,b.pull (inclusion R U) (OpenLift.incl_range R U).le⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.CompactPart
