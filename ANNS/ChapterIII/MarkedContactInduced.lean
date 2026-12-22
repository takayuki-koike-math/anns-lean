module

public import ANNS.ChapterIII.MarkedExtendGlobal

/-! # ANNS III.2.71–72. The entire full-center sequence on a hypersurface of maximal contact -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2600000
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

namespace CoefficientTransform

theorem induced_sequence (c : CoefficientTransform A n M C)
    (w : Dense (C.pull M.ideal.inclusionMap).ideal.supportᶜ)
    (f : r.FullCentres A (n+1) D) :
    ∃ (N E : FiniteIdeal T) (q : N.ideal.object ⟶ M.ideal.object) (s : Route q k),
      CoefficientTransform D n N E ∧
      q ≫ M.ideal.inclusionMap = N.ideal.inclusionMap ≫ π ∧
      s.FullCentres (C.pull M.ideal.inclusionMap) (factorial (n+1))
        (E.pull N.ideal.inclusionMap) := by
  induction r with
  | chart j =>
    obtain ⟨q,hq,e,v⟩ := M.slice C j
    rw [show D = A.pull j from f]
    exact ⟨_,_,q,.chart q,c.restrict j,e,v⟩
  | @blow _ _ _ Z b =>
    obtain ⟨e,a,rfl⟩ := f
    subst Z
    obtain ⟨q,t,u,z,v⟩ := c.induced_full b a (dense_locus w (factorial_pos _))
    exact ⟨_,_,q,.blow t,c.up b a,z,rfl,u,v⟩
  | comp r s ih il =>
    obtain ⟨B,f₁,f₂⟩ := f
    obtain ⟨N,E,q,t,u,e,v⟩ := ih c w f₁
    obtain ⟨L,G,j,l,a,d,z⟩ := il u (v.follow.dense w) f₂
    exact ⟨L,G,j ≫ q,t.comp l,a,by rw [Category.assoc,e,← Category.assoc,d,Category.assoc],
      v.comp z⟩

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
