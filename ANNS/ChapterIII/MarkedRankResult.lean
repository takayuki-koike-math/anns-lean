module

public import ANNS.ChapterIII.MarkedRankCompact

/-! # ANNS III.2.71–72. True finite modifications from the rank of the penultimate derivative ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2450000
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
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {K₀ : Set R.space} {d₀ : ℕ}

variable {F G₀ : List (FiniteIdeal R)}

variable {O O' : Type} [CommRing O] [CommRing O'] {I₀ J₀ P₀ : Ideal O} {I₁ : Ideal O'}

theorem full_rank_near (g : IsComplexManifold R)
    (w : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest g A n x) (hc : IsCompact K) :
    ∃ (U : Opens R.space) (k : ℕ), K ⊆ U ∧
      MaximalOrder (A.pull (inclusion R U)).ideal (n+1) ∧
      ClearsFull (A.pull (inclusion R U)) (n+1) univ k :=
  regular_clear_near g hc (fun x hx => (w x hx).regular hx.2)

theorem rank_drop (g : IsComplexManifold R)
    (w : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest g A n x) (hc : IsCompact K) :
    Drops A (n+1) K := by
  obtain ⟨U,k,v,_,t⟩ := full_rank_near g w hc
  exact ⟨U,k,v,t.clears⟩

theorem rank_lower (g : IsComplexManifold R)
    (w : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest g A n x) (hc : IsCompact K) :
    ∃ U : Opens R.space, K ⊆ U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U) (k : ℕ) (r : Route π k) (D : FiniteIdeal T),
        r.Unrestricted ∧ r.FullCentres (A.pull (inclusion R U)) (n+1) D ∧
        Steps π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) k ∧
        Over π ((inclusion R U).val.base ⁻¹' locus A.ideal (n+1)) ∧
        IsComplexManifold T ∧ MaximalOrder D.ideal n := by
  obtain ⟨U,k,v,h,c⟩ := full_rank_near g w hc
  let i := inclusion R U
  have g' : IsComplexManifold (R.restrict U) := OpenRestriction.manifold i g
  obtain ⟨T,π,r,D,t,f,s,b,u,z⟩ := ClearsFull.lower (A := A.pull i) (n := n) g' h c
  refine ⟨U,v,T,π,k,r,D,t,f,?_,?_,u,z⟩
  · rw [← A.locus_pull (inclusion R U)]
    exact s
  rw [← A.locus_pull (inclusion R U)]
  exact b

theorem rank_three (g : IsComplexManifold R)
    (hd : ∀ x ∈ K ∩ locus A.ideal (n+1), localDim R x ≤ 3)
    (w : ∀ x ∈ K ∩ locus A.ideal (n+1),
      ∃ u ∈ (A.derived g n).atPoint x, u ∉ maximalIdeal (LocalRing R x) ^ 2 ∧
      ∃ v ∈ (A.derived g n).atPoint x, v ∉ maximalIdeal (LocalRing R x) ^ 2 ⊔ Ideal.span {u})
    (hc : IsCompact K) : Drops A (n+1) K := by
  apply rank_drop g _ hc
  intro x hx
  obtain ⟨u,a,b,v,t,f⟩ := w x hx
  exact ⟨1,by simpa using hd x hx,u,a,b,v,t,f,True.intro⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
