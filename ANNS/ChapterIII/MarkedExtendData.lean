module

public import ANNS.ChapterIII.MarkedFlagSeparate
public import ANNS.ChapterIII.IdentitySteps

/-! # ANNS III.2.71–72. Extending all controlled transforms across the complement of a chart -/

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

namespace Route

/-- The exceptional product and all admissible controlled transforms are compared
on a cartesian square. Extra marks need not have cosupport contained in the chart. -/
structure Extension [LocallyRingedSpace.IsOpenImmersion i.val] (h : IsComplexManifold R) (a : Square i q π)
    (t : Route q k) (r : Route π k) : Prop where
  free : r.Unrestricted
  product : t.exceptionalProduct (OpenRestriction.manifold i h) =
    (r.exceptionalProduct h).pull a.lift
  along : ∀ {B : FiniteIdeal R} {m : ℕ} {H : FiniteIdeal L},
    t.Follow (B.pull i) m H → ∃ E, r.Follow B m E ∧ H = E.pull a.lift

theorem extend_chart (i : S ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (q : L ⟶ S) [LocallyRingedSpace.IsOpenImmersion q.val]
    (w : Over q ∅) :
    ∃ (a : Square i q (𝟙 R)) (r : Route (𝟙 R) 0), Extension g a (chart q) r ∧ r.exceptionalProduct g = 1 := by
  obtain ⟨a⟩ := Square.over_id i w
  let _ : LocallyRingedSpace.IsOpenImmersion (𝟙 R : R ⟶ R).val := iso_open (Iso.refl R)
  refine ⟨a,chart (𝟙 R),⟨iso_over (example_2_31_i g) (example_2_31_i g)
    (manifold_reduced g) (manifold_reduced g) (Iso.refl R),?_,?_⟩,rfl⟩
  · rw [exceptional_chart,exceptional_chart,FiniteIdeal.pull_one]
  intro B m H f
  refine ⟨_,chart_follow B m _,?_⟩
  rw [show H = (B.pull i).pull q from f,← FiniteIdeal.pull_comp,
    ← FiniteIdeal.pull_comp,a.comm]

theorem extend_blow [LocallyRingedSpace.IsOpenImmersion i.val]
    (g : IsComplexManifold R) (a : Square i q π) (b : Stage π Z) (c : Stage q W)
    (z : W = i.val.base ⁻¹' Z) (s : Z ⊆ range i.val.base) :
    Extension g a (blow c) (blow b) := by
  refine ⟨True.intro,?_,?_⟩
  · apply FiniteIdeal.ext
    intro y
    have e := exceptional_square (Z := Z) a
    rw [← z] at e
    exact congrArg (fun I : DefiningIdeal L => I.atPoint y) e.symm
  intro B m H f
  obtain ⟨v,rfl⟩ := f
  have u : AlongCenter B.ideal Z m := by
    apply (centre_iff g B.finite b.smooth).mpr
    intro x hx
    obtain ⟨y,rfl⟩ := s hx
    have d := v.locus_subset c.smooth.1
    rw [z,FiniteIdeal.locus_pull] at d
    exact d hx
  exact ⟨_,blow_follow b u,FiniteIdeal.up_square a b c rfl z u v⟩

end Route

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
