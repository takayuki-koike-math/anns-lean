module

public import ANNS.ChapterIII.MarkedClosePairOpen

/-! # ANNS III.2.71–72. Lift a close comparison over every point of the transformed cosupport. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {r₁ r₂ : R ⟶ S} {s₁ s₂ : T ⟶ L}
attribute [local instance] ClosePair.lOpen ClosePair.rOpen

theorem ClosePair.blow (b : Stage π Z) (c : ClosePair h A n (π.val.base y))
    (a : AlongCenter A.ideal Z (n+1)) (hy : y ∈ locus (A.up b a).ideal (n+1)) :
    ∃ c' : ClosePair (RegularCenter.manifold h b) (A.up b a) n y,
      ∃ q : c'.space ⟶ c.space,
        c'.left ≫ π = q ≫ c.left ∧ c'.right ≫ π = q ≫ c.right := by
  have e := c.same_inverse ((centre_iff h A.finite b.smooth).mp a)
  obtain ⟨L,q,⟨s⟩,⟨t⟩⟩ := common_squares b c.left c.right e
  obtain ⟨d,u⟩ := c.above (Route.blow_follow b a) s.lift t.lift q s.comm t.comm
  obtain ⟨p,hp⟩ := s.above (x := y) ⟨c.center,c.lPoint⟩
  have v := (d p (by
    rw [FiniteIdeal.support_pull,FiniteIdeal.derived_support,mem_preimage,hp]
    exact hy)).point
  exact ⟨⟨L,s.lift,t.lift,p,s.immersion,t.immersion,hp,v.symm.trans hp,d,u⟩,q,s.comm,t.comm⟩

theorem ClosePair.sequence (c : ClosePair h A n (π.val.base y))
    (a : r.Follow A (n+1) D) (hy : y ∈ locus D.ideal (n+1)) :
    ∃ c' : ClosePair (r.manifold h) D n y, ∃ q : c'.space ⟶ c.space,
      c'.left ≫ π = q ≫ c.left ∧ c'.right ≫ π = q ≫ c.right := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from a]
    exact c.chart i
  | blow b =>
    obtain ⟨l,rfl⟩ := a
    exact c.blow b l hy
  | @comp R T S π ρ k d r s ih il =>
    obtain ⟨E,p,q⟩ := a
    obtain ⟨c₀,j,e,t⟩ := ih (y := ρ.val.base y) c p (q.loci (r.manifold h) hy)
    obtain ⟨c',j',e',t'⟩ := il c₀ q hy
    refine ⟨c',j' ≫ j,?_,?_⟩
    · rw [← Category.assoc,e',Category.assoc,e,Category.assoc]
    · rw [← Category.assoc,t',Category.assoc,t,Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
