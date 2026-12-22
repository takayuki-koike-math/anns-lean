module

public import ANNS.ChapterIII.NaturalCurveImage

/-! # ANNS III.2.71–72. The compact test and discreteness on the surface itself -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 930000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets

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

open Reduction Monomial.Separation SurfaceDescent.Curve
variable {A B C K : Set R.space} {W Y : Set T.space} {P : Set S.space}
variable {f : S ⟶ R} {g : L ⟶ S} {q : S.space} {o : L.space}
open Branches
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {a : E}
variable {F G : H 2 → ℂ} {φ : ℂ → ℂ} {z : H 3} {p : H 2} {t : ℂ}

/-- Every subset of a set with no accumulation point is closed. -/
theorem all_closed {X : Type} [TopologicalSpace X] {D E : Set X}
    (a : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ D) (u : E ⊆ D) : IsClosed E := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  filter_upwards [eventually_nhdsWithin_iff.mp (a x)] with y hy h
  by_cases e : y = x
  · exact hx (e ▸ h)
  exact hy e (u h)

theorem scattered (u : ∀ x, AnalyticAt ℂ φ x)
    {D : Set (surface φ).space} (d : Thin (surface φ) D) : Scattered (surface φ) D := by
  intro x
  have l : D \ {x} ⊆ Set.range (ν u) := (sdiff_subset.trans d.inside).trans (image u).ge
  have c : IsClosed (D \ {x}) := by
    have h := (proper u).isClosedMap _ (all_closed (pull_discrete u d)
      (preimage_mono (show D \ {x} ⊆ D from sdiff_subset)))
    rwa [Set.image_preimage_eq_of_subset l] at h
  have h : x ∉ D \ {x} := fun h => h.2 rfl
  filter_upwards [c.isOpen_compl.mem_nhds h] with y hy he
  exact by_contra fun h' => hy ⟨he,h'⟩

theorem detects (u : ∀ x, AnalyticAt ℂ φ x) :
    Detects (surface φ) (ν u '' Metric.closedBall 0 1) := by
  refine ⟨(isCompact_closedBall (0 : ℂ) 1).image (continuous u),⟨_,on_curve u 0⟩,?_⟩
  intro D d hd
  obtain ⟨z,hz,l⟩ := ((pull_discrete u d 0).and
    (mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one))).exists
  exact hz (hd ⟨⟨z,l,rfl⟩,on_curve u z⟩)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower.Sheets
