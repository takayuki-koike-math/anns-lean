module

public import ANNS.ChapterIII.MarkedPointTailRank
public import ANNS.ChapterIII.MonomialAdaptedOpen

/-! # ANNS III.2.71–72. Propagation of coordinate centers once the positive-length cosupports are discrete -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

theorem PointTail.next (u : PointTail A n) (f : r.FullCentres A n D) :
    PointTail D n := by
  constructor
  intro S ρ d s G t v
  exact u.discrete (f.comp t) (by omega)

theorem Route.FullCentres.transport (f : r.FullCentres A n D)
    (hn : 0 < n) (v : Dense A.ideal.supportᶜ) (p : PointTail A n) :
    ∀ {ι : Type} [Fintype ι] {ℱ : ι → Set R.space} (w : Boundary ℱ),
      CompatibleCenter ℱ (locus A.ideal n) →
      ∃ (σ : Type) (_s : Fintype σ) (ℰ : σ → Set T.space), Boundary ℰ ∧
        selected ℰ Finset.univ = r.boundary w.manifold (selected ℱ Finset.univ) ∧
        CompatibleCenter ℰ (locus D.ideal n) := by
  induction r with
  | chart i =>
    intro ι h ℱ w z
    rw [show D = A.pull i from f,FiniteIdeal.locus_pull,Route.boundary_chart]
    exact ⟨ι,h,_,w.restrict i,selected_inverse i ℱ _,z.restrict i⟩
  | @blow _ _ _ Z b =>
    intro ι h ℱ w z
    have e := f.1
    subst Z
    have a := w.adapted z b
    refine ⟨Option ι,inferInstance,_,a,?_,?_⟩
    · rw [Route.boundary_blow,w.selected_after]
    exact a.discrete_center (dense_locus (f.follow.dense v) hn)
      (p.discrete f (by decide))
  | comp r s ih il =>
    intro ι h ℱ w z
    obtain ⟨B,f₁,f₂⟩ := f
    obtain ⟨σ,hσ,ℰ,t,e,a⟩ := ih f₁ v p w z
    obtain ⟨τ,hτ,G,q,u,y⟩ := il f₂ (f₁.follow.dense v) (p.next f₁) t a
    refine ⟨τ,hτ,G,q,?_,y⟩
    rw [Route.boundary_comp,← e,u]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
