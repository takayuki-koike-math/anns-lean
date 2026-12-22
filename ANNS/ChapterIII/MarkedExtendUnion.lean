module

public import ANNS.ChapterIII.MarkedExtendJoin

/-! # ANNS III.2.71–72. Separated neighborhoods and the union of compact targets -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2400000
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

variable {t : Route q k} {H : FiniteIdeal L}

variable {i' : T ⟶ R} {j' : L ⟶ R} {Q : Set R.space}

theorem Clears.on_union (g : IsComplexManifold R) (e : Disjoint (U : Set R.space) (V : Set R.space))
    (a : Clears (A.pull (inclusion R U)) n univ k)
    (b : Clears (A.pull (inclusion R V)) n univ d) :
    Clears (A.pull (inclusion R (U ⊔ V))) n univ (k+d) := by
  let i := inclusion R (U ⊔ V)
  obtain ⟨j,hj,f⟩ := sub_open (inclusion R U) i (by
    rw [OpenLift.incl_range,OpenLift.incl_range]; exact subset_union_left)
  obtain ⟨l,hl,z⟩ := sub_open (inclusion R V) i (by
    rw [OpenLift.incl_range,OpenLift.incl_range]; exact subset_union_right)
  apply Clears.join j l (OpenRestriction.manifold i g)
  · intro y _
    rcases y.property with hu|hv
    · exact Or.inl ⟨⟨y.val,hu⟩,(embedding i).injective (map_comp _ _ f _)⟩
    exact Or.inr ⟨⟨y.val,hv⟩,(embedding i).injective (map_comp _ _ z _)⟩
  · apply disjoint_left.mpr
    rintro x ⟨y,rfl⟩ ⟨_,w,r⟩
    have t : i.val.base (l.val.base y) ∈ (U : Set R.space) := by
      rw [← r,map_comp _ _ f]
      exact w.property
    rw [map_comp _ _ z] at t
    exact disjoint_left.mp e t y.property
  · rwa [← FiniteIdeal.pull_comp,f]
  rwa [← FiniteIdeal.pull_comp,z]

theorem Drops.union (g : IsComplexManifold R) (ha : IsCompact K) (hb : IsCompact Q)
    (h : Disjoint K Q) (a : Drops A n K) (b : Drops A n Q) : Drops A n (K ∪ Q) := by
  let _ := g.hausdorff
  obtain ⟨X,Y,hX,hY,x,y,e⟩ := SeparatedNhds.of_isCompact_isCompact ha hb h
  obtain ⟨U,k,u,i,p⟩ := a.on_window (V := ⟨X,hX⟩) x
  obtain ⟨V,d,v,j,q⟩ := b.on_window (V := ⟨Y,hY⟩) y
  exact ⟨U ⊔ V,k+d,union_subset_union u v,Clears.on_union g (e.mono i j) p q⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
