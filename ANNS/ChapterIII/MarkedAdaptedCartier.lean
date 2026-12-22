module

public import ANNS.ChapterIII.MarkedAdaptedReduction

/-! # ANNS III.2.71–72. Admissible Cartier centers and common components of the boundary. -/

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

variable {t : Route q k} {H : FiniteIdeal L}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

theorem identity_codimension (g : IsComplexManifold R) (v : Stage (𝟙 R) Z) :
    PureCodim R Z 1 := by
  have h := Monomial.empty_boundary g
  have e : selected (fun _ : Empty => (∅ : Set R.space)) Finset.univ = ∅ := by
    ext x; simp [selected]
  exact ((h.adapted (h.disjoint_center v (by rw [e]; simp)) v).one none).2

theorem SimpleEquation.adapted_clear (g : IsComplexManifold R) (w : SimpleEquation M)
    (v : Normal R (M.ideal.support ∪ Z)) :
    AdaptedResolution Z M 1 K := by
  have t : IsClosed (M.ideal.support \ M.ideal.support) := by
    rw [sdiff_self]; exact isClosed_empty
  obtain ⟨b,a,_,e⟩ := w.component_stage g (w.smooth g) Subset.rfl t
  rw [union_comm] at v
  apply AdaptedResolution.blow b a (Respects.divisor v b.smooth (w.codimension g))
  apply AdaptedResolution.finish
  rw [locus_one,e,sdiff_self]
  exact empty_subset _

theorem SimpleEquation.adapted_of_separate (g : IsComplexManifold R)
    (w : SimpleEquation M) (v : Normal R Z)
    (s : ∀ N : FiniteIdeal R, SimpleEquation N →
      N.ideal.support ⊆ closure (N.ideal.support \ Z) → AdaptedResolution Z N 1 K) :
    AdaptedResolution Z M 1 K := by
  obtain ⟨F,b,a,e,t,f⟩ := w.remove_common g v.1.2.1
  apply AdaptedResolution.blow b a (Respects.hypersurface v b.smooth (identity_codimension g b) e)
  rw [union_eq_self_of_subset_right e]
  apply s _ t
  rw [f]
  exact closure_mono (fun _ hx => ⟨subset_closure hx,hx.2⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
