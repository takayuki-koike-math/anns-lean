module

public import ANNS.ChapterIII.NaturalContactPoint

/-! # ANNS III.2.71–72. A smooth center can cover only one of two branches locally -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 810000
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

open Branches

/-- A map to the singular locus meets both local branches in its germ. -/
structure Both (A : Set R.space) (f : S ⟶ R) (q : S.space)
    (B C : Set R.space) : Prop where
  image : ∀ z, f.val.base z ∈ singular R
  avoids : Dense (f.val.base ⁻¹' A)ᶜ
  left : Branches.Analytic R (f.val.base q) (setGerm R (f.val.base q) B)
  right : Branches.Analytic R (f.val.base q) (setGerm R (f.val.base q) C)
  localCover : ∀ᶠ x in 𝓝 (f.val.base q), x ∈ singular R → x ∈ B ∪ C
  escapesLeft : ¬ ∀ᶠ z in 𝓝 q, f.val.base z ∈ B
  escapesRight : ¬ ∀ᶠ z in 𝓝 q, f.val.base z ∈ C

theorem one_side (h : IsComplexSpace T) (w : Smooth T W) (b : y ∈ W)
    (i : W ⊆ π.val.base ⁻¹' singular R)
    (l : Branches.Analytic R (π.val.base y) (setGerm R (π.val.base y) B))
    (r : Branches.Analytic R (π.val.base y) (setGerm R (π.val.base y) C))
    (e : ∀ᶠ x in 𝓝 (π.val.base y), x ∈ singular R → x ∈ B ∪ C) :
    (∀ᶠ z in 𝓝 y, z ∈ W → π.val.base z ∈ B) ∨
    (∀ᶠ z in 𝓝 y, z ∈ W → π.val.base z ∈ C) := by
  obtain ⟨n,a⟩ := w.2 _ b
  have p := a.irreducible h (analytic_all.mp w.1 _)
  refine p.cover h (Branches.Analytic.preimage π l) (Branches.Analytic.preimage π r) ?_
  rw [← set_union,set_le]
  exact (π.val.base.hom.continuous.continuousAt.eventually e).mono
    fun z hz hw => hz (i hw)

theorem Both.covered (c : Both A (ρ ≫ π) q B C) (v : Over π A) (w : AnalyticSubset T W)
    (l : singular R ⊆ A ∪ π.val.base '' W) : ∀ z, ρ.val.base z ∈ W := by
  have b : ((ρ ≫ π).val.base ⁻¹' A)ᶜ ⊆ ρ.val.base ⁻¹' W := by
    intro z hz
    obtain hz' | ⟨u,hu,e⟩ := l (c.image z)
    · exact (hz hz').elim
    have eq : ρ.val.base z = u := v.away.injective hz e.symm
    exact show ρ.val.base z ∈ W from eq.symm ▸ hu
  exact fun z => (closure_minimal b ((analytic_closed w).preimage
    ρ.val.base.hom.continuous)) (c.avoids z)

theorem Both.excludes (c : Both A (ρ ≫ π) q B C) (v : Over π A) (w : Smooth T W)
    (i : W ⊆ π.val.base ⁻¹' singular R) : ¬ singular R ⊆ A ∪ π.val.base '' W := by
  intro l
  have a := c.covered v w.1 l
  rcases one_side v.source w (a q) i c.left c.right c.localCover with d | d
  · exact c.escapesLeft ((ρ.val.base.hom.continuous.continuousAt.eventually d).mono
      fun z hz => hz (a z))
  exact c.escapesRight ((ρ.val.base.hom.continuous.continuousAt.eventually d).mono
    fun z hz => hz (a z))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.NaturalTower
