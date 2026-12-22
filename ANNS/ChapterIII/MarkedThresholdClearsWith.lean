module

public import ANNS.ChapterIII.MarkedThresholdPull

/-! # ANNS III.2.71–72. Marked resolution with a common labelled boundary for earlier factors -/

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

def ClearsWith (h : Boundary D) (A : FiniteIdeal R) (m : ℕ) (K : Set R.space) (k : ℕ) : Prop :=
  ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (B : FiniteIdeal T)
    (σ : Type) (_ : Fintype σ) (F : σ → Set T.space) (f : Boundary F),
    r.Unrestricted ∧ r.Follow A m B ∧ Preserves π h f ∧
    π.val.base '' locus B.ideal m ⊆ Kᶜ

namespace ClearsWith

theorem clears (v : ClearsWith h A m K k) : Clears A m K k := by
  obtain ⟨T,π,r,B,_,_,_,_,p,t,_,z⟩ := v
  exact ⟨T,π,r,B,p,t,z⟩

theorem start (h : Boundary D) (v : locus A.ideal m ⊆ Kᶜ) : ClearsWith h A m K 0 := by
  obtain ⟨r,p,t⟩ := route_id h.manifold
  refine ⟨R,_,r,A,ι,_,D,h,p,t _ _,Preserves.id h,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact v hx

theorem prepend (p : r.Unrestricted) (t : r.Follow A m B) (e : Preserves π h f)
    (v : ClearsWith f B m (π.val.base ⁻¹' K) d) : ClearsWith h A m K (k+d) := by
  obtain ⟨S,ρ,s,P,τ,_,G,g,q,l,w,z⟩ := v
  refine ⟨S,_,r.comp s,P,τ,_,G,g,⟨p,q⟩,t.comp l,e.comp w,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  exact z ⟨x,hx,rfl⟩

theorem step (b : Stage π Z) (a : AlongCenter A.ideal Z m) (e : Preserves π h f)
    (v : ClearsWith f (A.up b a) m (π.val.base ⁻¹' K) d) : ClearsWith h A m K (d+1) := by
  rw [Nat.add_comm]
  exact prepend (r := .blow b) True.intro (Route.blow_follow b a) e v

theorem congr {A' : FiniteIdeal R} (e : Equivalent A m A' n) (v : ClearsWith h A m K k) :
    ClearsWith h A' n K k := by
  obtain ⟨T,π,r,B,σ,_,F,f,p,t,w,z⟩ := v
  obtain ⟨B',t',d',_⟩ := e.compare t
  exact ⟨T,π,r,B',σ,_,F,f,p,t',w,by rwa [d']⟩

end ClearsWith

end Threshold

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
