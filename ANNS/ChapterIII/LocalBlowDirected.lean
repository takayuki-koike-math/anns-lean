module

public import ANNS.ChapterIII.LocalBlowAway

/-! # ANNS III.2.71–72. Directed unions of proper modifications with finite factorizations over compact subsets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1220000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
attribute [local instance] OpenLift.incl_open IdentityGluing.Square.immersion
variable {G N Q P : LocRingSpC} {d k : ℕ} {ι : Type}
variable {π : G ⟶ R} {i : T ⟶ R} {ρ : S ⟶ T} {b : L ⟶ R}
variable {ψ : N ⟶ G} {j : L ⟶ T} {φ : Q ⟶ L} {σ : N ⟶ T}
variable {U V : Opens R.space} {W K Z : Set R.space} {A B : Set T.space}
variable {X : Set G.space}
open Reduction OpenRestriction PointPrincipal Crossings
open Monomial.Separation Parallel
attribute [local instance] Chart.opened
variable {C D E : Chart W} {P₀ : ι → Chart W}

theorem Compatible.modification (a : Compatible P₀) (h : IsComplexSpace R)
    (hr : Reduced R) (c : Covers P₀) (w : AnalyticSubset R W) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), Over π W ∧ Restricts π P₀ := by
  obtain ⟨G,π,g,r,p,t⟩ := a.glue h c
  exact ⟨G,π,⟨g,h,r,hr,p,t.onto c,w,t.dense c,t.away c w⟩,t⟩

theorem Compatible.compact [Nonempty ι] (a : Compatible P₀)
    (c : Covers P₀) (k : IsCompact K) : ∃ j, K ⊆ (P₀ j).region := by
  apply k.elim_directed_cover (fun j => ((P₀ j).region : Set R.space))
    (fun j => (P₀ j).region.isOpen)
  · exact fun x _ => mem_iUnion.mpr (c x)
  intro i j
  obtain ⟨l,s,t⟩ := a i j
  exact ⟨l,s.region,t.region⟩

theorem Restricts.near (a : Restricts π P₀) (k : IsCompact K)
    {l : ι} (u : K ⊆ (P₀ l).region)
    (b : Factored (P₀ l).proj ((P₀ l).incl.val.base ⁻¹' W)) :
    FiniteNear π W K := by
  obtain ⟨D⟩ := a l
  obtain ⟨Q,j,S,f,n,hj,v,⟨E⟩,s⟩ := b.on_opens.near (P₀ l).proper.target
    (compact_preimage_open (P₀ l).incl u k)
  refine ⟨Q,j ≫ (P₀ l).incl,S,f,n,comp_open _ _,?_,⟨nested D E⟩,s⟩
  intro x hx
  obtain ⟨y,rfl⟩ := u hx
  obtain ⟨z,rfl⟩ := v hx
  exact ⟨z,rfl⟩

/-- Gluing over directed open covers, including iterated gluings where
there need not be a finite number of stages on any of the pieces. -/
theorem Compatible.centers [Nonempty ι] (a : Compatible P₀)
    (h : IsComplexSpace R) (hr : Reduced R) (c : Covers P₀)
    (w : AnalyticSubset R W) (z : SmoothOff R W)
    (b : ∀ j, Factored (P₀ j).proj ((P₀ j).incl.val.base ⁻¹' W)) :
    ∃ (G : LocRingSpC) (π : G ⟶ R), ModificationByCenters π W ∧ Restricts π P₀ := by
  obtain ⟨G,π,p,t⟩ := a.modification h hr c w
  refine ⟨G,π,⟨p,of_near p z ?_⟩,t⟩
  intro K k
  obtain ⟨l,u⟩ := a.compact c k
  exact t.near k u (b l)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.LocalBlowups
