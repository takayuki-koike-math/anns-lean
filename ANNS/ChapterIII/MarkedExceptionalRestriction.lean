module

public import ANNS.ChapterIII.MarkedExceptionalProduct

/-! # ANNS III.2.71–72. Simultaneous open restriction including the total product of exceptional ideals -/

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

theorem Route.restrict_product (h : IsComplexManifold R) (p : r.Unrestricted) :
    ∀ {S : LocRingSpC} (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val],
      ∃ (L : LocRingSpC) (q : L ⟶ S) (D : Square i q π) (s : Route q k),
        s.Unrestricted ∧ s.exceptionalProduct (OpenRestriction.manifold i h) =
          (r.exceptionalProduct h).pull D.lift ∧ ∀ {A : FiniteIdeal R} {n : ℕ} {F : FiniteIdeal T},
          r.Follow A n F → s.Follow (A.pull i) n (F.pull D.lift) := by
  induction r with
  | chart j =>
    intro S i hi
    obtain ⟨L,q,⟨D⟩⟩ := inverse_image i j
    have a := OpenRestriction.empty D p
    obtain ⟨e,he⟩ := iso_of_empty a
    let _ : LocallyRingedSpace.IsOpenImmersion q.val := he ▸ iso_open e
    refine ⟨L,q,D,.chart q,a,?_,?_⟩
    · rw [exceptional_chart,exceptional_chart,FiniteIdeal.pull_one]
    intro A n F f
    change F.pull D.lift = (A.pull i).pull q
    rw [show F = A.pull j from f,← FiniteIdeal.pull_comp,D.comm,FiniteIdeal.pull_comp]
  | blow b =>
    intro S i hi
    obtain ⟨L,q,⟨D⟩⟩ := inverse_image i _
    have t := stage_pull D b
    refine ⟨L,q,D,.blow t,True.intro,?_,?_⟩
    · apply FiniteIdeal.ext
      intro y
      exact congrArg (fun I : DefiningIdeal L => I.atPoint y) (exceptional_square D).symm
    intro A n F f
    obtain ⟨a,rfl⟩ := f
    refine ⟨a.restrict i,?_⟩
    exact (FiniteIdeal.up_square D b t rfl rfl a (a.restrict i)).symm
  | comp r s ih il =>
    intro S i hi
    obtain ⟨u,v⟩ := p
    obtain ⟨T,q,D,m,b,e,f⟩ := ih h u i
    obtain ⟨L,σ,E,l,d,z,g⟩ := il (r.manifold h) v D.lift
    refine ⟨L,_,D.compose E,m.comp l,⟨b,d⟩,?_,?_⟩
    · rw [Route.exceptional_comp,Route.exceptional_comp,e,z,FiniteIdeal.pull_mul,
        ← FiniteIdeal.pull_comp,← FiniteIdeal.pull_comp,← E.comm]
      rfl
    intro A n F e
    obtain ⟨B,w,z⟩ := e
    exact (f w).comp (g z)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
