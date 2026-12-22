module

public import ANNS.ChapterIII.MarkedLiftedRoute

/-! # ANNS III.2.71–72. Lifting a prescribed finite sequence on the contact hypersurface -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3800000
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
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
variable {e : S ≅ M.ideal.object} {P : FiniteIdeal L} {t : Route q k}

namespace CoefficientTransform
variable (c : CoefficientTransform A n M C)
include c

theorem lift_route (e : S ≅ M.ideal.object) (p : t.Unrestricted)
    (v : G = (C.pull M.ideal.inclusionMap).pull e.hom)
    (f : t.Follow G (factorial (n+1)) P) : Lifted A n M C e q k P := by
  induction t generalizing R with
  | chart i =>
    rw [show P = G.pull i from f]
    exact c.lift_iso e p v
  | blow b =>
    obtain ⟨g,rfl⟩ := f
    exact c.lift_stage e b v g
  | comp r s ih il =>
    obtain ⟨G',f',g'⟩ := f
    obtain ⟨a,b⟩ := p
    obtain ⟨T,π,l,D,N,E,u,h,d,m,w,j,y⟩ := ih c e a v f'
    obtain ⟨T',ρ,l',D',N',E',u',h',d',m',w',j',y'⟩ :=
      il (c.tail m d w) u b y g'
    refine ⟨T',_,l.comp l',D',N',E',u',⟨h,h'⟩,d.comp d',m.comp m',w.comp w',?_,y'⟩
    rw [← Category.assoc N'.ideal.inclusionMap,← Category.assoc u'.hom,j',
      Category.assoc,Category.assoc,j,Category.assoc]

theorem lift_sequence {q : L ⟶ M.ideal.object} {t : Route q k}
    (p : t.Unrestricted)
    (f : t.Follow (C.pull M.ideal.inclusionMap) (factorial (n+1)) P) :
    ∃ (T : LocRingSpC) (π : T ⟶ R) (r : Route π k) (D N E : FiniteIdeal T)
      (u : L ≅ N.ideal.object), r.Unrestricted ∧ r.Follow A (n+1) D ∧
        r.Follow M 1 N ∧ r.Follow C (factorial (n+1)) E ∧
        u.hom ≫ N.ideal.inclusionMap ≫ π = q ≫ M.ideal.inclusionMap ∧
        P = (E.pull N.ideal.inclusionMap).pull u.hom := by
  obtain ⟨T,π,r,D,N,E,u,h,d,m,w,j,y⟩ :=
    c.lift_route (Iso.refl _) p (C.pull M.ideal.inclusionMap).pull_id.symm f
  exact ⟨T,π,r,D,N,E,u,h,d,m,w,by simpa using j,y⟩

end CoefficientTransform

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
