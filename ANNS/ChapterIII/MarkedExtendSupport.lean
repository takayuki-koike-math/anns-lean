module

public import ANNS.ChapterIII.MarkedExtendClears

/-! # ANNS III.2.71–72. Dropping over the part of a set in the cosupport suffices -/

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
variable {g : IsComplexManifold R} {l : ℕ}
open PointPrincipal
open Components

variable {V₁ : Opens M.ideal.object.space}

variable {t : Route q k} {H : FiniteIdeal L}

namespace Drops

theorem mono (a : Drops A n K) (v : Z ⊆ K) : Drops A n Z := by
  obtain ⟨U,k,w,t⟩ := a
  exact ⟨U,k,v.trans w,t⟩

theorem of_inter (g : IsComplexManifold R) (a : Drops A n (K ∩ locus A.ideal n)) :
    Drops A n K := by
  obtain ⟨U,k,w,t⟩ := a
  let V : Opens R.space := ⟨(U : Set R.space) ∪ (locus A.ideal n)ᶜ,
    U.isOpen.union (analytic_closed (analytic_locus g A.finite n)).isOpen_compl⟩
  let i := inclusion R V
  have hV : K ⊆ V := by
    intro x hx
    by_cases h : x ∈ locus A.ideal n
    · exact Or.inl (w ⟨hx,h⟩)
    exact Or.inr h
  have hh : range (inclusion R U).val.base ⊆ range i.val.base := by
    rw [OpenLift.incl_range,OpenLift.incl_range]
    exact subset_union_left
  obtain ⟨j,hj,e⟩ := sub_open (inclusion R U) i hh
  have hs : locus (A.pull i).ideal n ⊆ range j.val.base := by
    rw [FiniteIdeal.locus_pull]
    intro y hy
    have m : i.val.base y ∈ range (inclusion R U).val.base := by
      rw [OpenLift.incl_range]
      exact Or.resolve_right y.property (fun u => u hy)
    obtain ⟨x,hx⟩ := m
    refine ⟨x,(embedding i).injective ?_⟩
    exact (map_comp _ _ e x).trans hx
  refine ⟨V,k,hV,Clears.extend j (OpenRestriction.manifold i g) hs ?_⟩
  rw [preimage_univ,← FiniteIdeal.pull_comp,e]
  exact t

theorem inter_iff (g : IsComplexManifold R) :
    Drops A n (K ∩ locus A.ideal n) ↔ Drops A n K :=
  ⟨of_inter g,fun v => v.mono inter_subset_left⟩

theorem off (g : IsComplexManifold R) (e : Disjoint K (locus A.ideal n)) :
    Drops A n K :=
  (Clears.start g (disjoint_left.mp e.symm)).drops g

end Drops

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
