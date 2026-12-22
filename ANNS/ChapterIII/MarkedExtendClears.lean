module

public import ANNS.ChapterIII.MarkedExtendRoute

/-! # ANNS III.2.71–72. Equality of the attainable lengths over a neighborhood of the cosupport -/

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

theorem Route.extend [LocallyRingedSpace.IsOpenImmersion i.val] (g : IsComplexManifold R)
    (hs : locus A.ideal n ⊆ range i.val.base)
    (p : t.Unrestricted) (f : t.Follow (A.pull i) n H) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (a : Square i q π) (r : Route π k) (D : FiniteIdeal T),
      Extension g a t r ∧ r.Follow A n D ∧ H = D.pull a.lift ∧
        locus D.ideal n ⊆ range a.lift.val.base := by
  obtain ⟨T,π,a,r,e,_,_⟩ := extend_aux p f i g (analytic_locus g A.finite n)
    hs (A.locus_pull i n).le
  obtain ⟨D,v,z⟩ := e.along f
  exact ⟨T,π,a,r,D,e,v,z,(v.loci g).trans (a.above_support hs)⟩

theorem Clears.extend (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (hs : locus A.ideal n ⊆ range i.val.base)
    (a : Clears (A.pull i) n (i.val.base ⁻¹' K) k) : Clears A n K k := by
  obtain ⟨L,q,t,H,p,f,w⟩ := a
  obtain ⟨T,π,Y,r,D,e,u,rfl,j⟩ := Route.extend g hs p f
  refine ⟨T,π,r,D,e.free,u,?_⟩
  rintro _ ⟨y,hy,rfl⟩ z
  obtain ⟨x,rfl⟩ := j hy
  rw [Y.point] at z
  rw [FiniteIdeal.locus_pull] at w
  exact w ⟨x,hy,rfl⟩ z

theorem Clears.extend_iff (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (hs : locus A.ideal n ⊆ range i.val.base) :
    Clears (A.pull i) n (i.val.base ⁻¹' K) k ↔ Clears A n K k :=
  ⟨extend i g hs,fun a => a.restrict i⟩

theorem Clears.of_inter (g : IsComplexManifold R)
    (a : Clears A n (K ∩ locus A.ideal n) k) : Clears A n K k := by
  obtain ⟨T,π,r,D,p,f,w⟩ := a
  refine ⟨T,π,r,D,p,f,?_⟩
  rintro _ ⟨y,hy,rfl⟩ z
  exact w ⟨y,hy,rfl⟩ ⟨z,f.loci g hy⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
