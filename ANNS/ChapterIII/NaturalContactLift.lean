module

public import ANNS.ChapterIII.NaturalContact

/-! # ANNS III.2.71–72. Lifting a test map through an arbitrary smooth blow-up -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower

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

variable {u : S ⟶ T} {X : LocRingSpC} {t : X ⟶ T}

theorem Contact.invertible (c : Contact A f g o) (e : u ≫ π = f)
    (h : W ⊆ π.val.base ⁻¹' A) (y : AnalyticSubset T W) (v : IsComplexSpace T) :
    Modules.Invertible (extendIdeal (g ≫ u) (vanishing T W)).asModule := by
  let D := extendIdeal (g ≫ u) (vanishing T W)
  have hs : D.support ⊆ {o} := by
    rw [show D = extendIdeal (g ≫ u) (vanishing T W) from rfl,extend_support,support_vanishing y]
    intro z hz
    apply c.isolated
    rw [← e,← Category.assoc]
    exact h hz
  apply invertible_reduced c.space c.reduced (extend_finite _ (finite_vanishing v y))
    (c.dense.mono (compl_subset_compl.mpr hs))
  intro z
  by_cases hz : z ∈ D.support
  · have ez : z = o := hs hz
    subst z
    rw [show D = extendIdeal (g ≫ u) (vanishing T W) from rfl,extend_support,support_vanishing y] at hz
    exact c.principal e h y hz
  change (D.atPoint z).IsPrincipal
  rw [D.off_support hz]
  exact (Submodule.isPrincipal_iff _).mpr ⟨1,Ideal.span_singleton_one.symm⟩

theorem Contact.lift (c : Contact A f g o) (e : u ≫ π = f)
    (h : W ⊆ π.val.base ⁻¹' A) (b : Stage t W) :
    ∃ v : L ⟶ X, v ≫ t = g ≫ u :=
  ((RegularCenter.universal b).universal _ c.space
    (c.invertible e h b.over.analytic b.over.target)).exists

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
