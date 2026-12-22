module

public import ANNS.ChapterIII.MarkedPointTailPatch

/-! # ANNS III.2.71–72. A single full step suffices to leave only isolated maximal points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2650000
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

variable {t : Route q k} {H : FiniteIdeal L}

theorem reduction_surface_at (g : IsComplexManifold R) (hd : localDim R x ≤ 2)
    (o : HasOrder (A.atPoint x) (n+1)) : x ∈ reductionRegion A (n+1) := by
  obtain ⟨T,i,hi,y,M,C,rfl,c⟩ := contact_chart g o
  have t := OpenRestriction.manifold i g
  have e : localDim T y ≤ 2 := by rw [← Dimension.open_eq i]; exact hd
  obtain ⟨U,u,w⟩ := local_dim_open t e
  let j := inclusion T U
  have d : ∀ z, localDim (T.restrict U) z ≤ 2 := by
    intro z
    rw [← Dimension.open_eq j]
    exact w _ z.property
  refine ⟨_,j ≫ i,comp_open j i,⟨⟨y,u⟩,rfl⟩,?_⟩
  rw [FiniteIdeal.pull_comp]
  exact .surface (c.pull j) d

theorem reduction_rank (g : IsComplexManifold R)
    (hx : x ∈ locus A.ideal (n+1))
    (hd : localDim R x ≤ ↑(d+2))
    (u : (A.derived g n).rankAtLeast x (d+1)) :
    x ∈ reductionRegion A (n+1) := by
  induction d generalizing R n with
  | zero =>
    exact reduction_surface_at g (by simpa using hd) ⟨hx,FiniteIdeal.rank_maximum g u⟩
  | succ d ih =>
    obtain ⟨T,i,hi,M,p,rfl,t,v⟩ := FiniteIdeal.rank_contact g hx u
    have c := CoefficientTransform.start t
    change p.val ∈ i.val.base ⁻¹' reductionRegion A (n+1)
    rw [← reduction_pull]
    apply c.reduction_at p
    obtain ⟨l,e⟩ : ∃ l, factorial (n+1) = l+1 :=
      ⟨factorial (n+1)-1,by have := factorial_pos (n+1); omega⟩
    rw [e]
    apply ih c.space _ _ (FiniteIdeal.trace_rank (OpenRestriction.manifold i g) e p
      t.toSimpleEquation v)
    · rw [← e,c.trace,FiniteIdeal.locus_pull]
      exact hx
    apply t.toSimpleEquation.slice_bound (OpenRestriction.manifold i g)
    rw [← Dimension.open_eq i]
    exact hd

theorem RankTest.reduction (w : RankTest g A n x) (hx : x ∈ locus A.ideal (n+1)) :
    x ∈ reductionRegion A (n+1) := by
  obtain ⟨d,e,h⟩ := w
  exact reduction_rank g hx e h

theorem rank_point_tail (g : IsComplexManifold R)
    (w : ∀ x ∈ locus A.ideal (n+1), RankTest g A n x) : PointTail A (n+1) :=
  point_tail_of_locus g (fun x hx => (w x hx).reduction hx)

theorem rank_point_tail_near (g : IsComplexManifold R)
    (w : ∀ x ∈ K ∩ locus A.ideal (n+1), RankTest g A n x) :
    ∃ U : Opens R.space, K ⊆ U ∧
      RegularMark (A.pull (inclusion R U)) (n+1) ∧ PointTail (A.pull (inclusion R U)) (n+1) :=
  reduction_near g (fun x hx => (w x hx).reduction hx.2)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
