module

public import ANNS.ChapterIII.MarkedHypersurfaceStrictLine

/-! # ANNS III.2.71–72. Restriction of the full maximum-order sequence to the strict hypersurfaces. -/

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

open Reduction
open SurfaceDescent.Curve SurfaceDescent
open scoped ENat
variable {A B : FiniteIdeal R} {D E : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
variable {r : Route π k} {s : Route ρ d}
variable {Y X : Set T.space} {K Z₀ : Set R.space}
variable {i : S ⟶ R} {j : L ⟶ T} {q : L ⟶ S} {W : Set S.space}
open OpenRestriction
open Dimension
open PointPrincipal
open Components
open Branches

theorem Route.Follow.strict_steps (f : r.Follow A n D) (h : IsComplexManifold R)
    (p : r.Unrestricted) (hn : 0 < n) (w : MaximalOrder A.ideal n)
    (v : Modules.Invertible A.ideal.asModule) {W : Set A.carrierSpace.space}
    (u : AnalyticSubset A.carrierSpace W) (d : Dense Wᶜ)
    (a : A.embed.val.base ⁻¹' locus A.ideal n ⊆ W) :
    ∃ q : D.carrierSpace ⟶ A.carrierSpace, q ≫ A.embed = D.embed ≫ π ∧ Steps q W k := by
  induction r with
  | chart i =>
    rw [show D = A.pull i from f]
    obtain ⟨q,e,b⟩ := carrier_iso A h i p
    exact ⟨q,e,.iso b⟩
  | @blow R T π Z b =>
    obtain ⟨e,rfl⟩ := f
    have c : A.embed.val.base ⁻¹' Z ⊆ W :=
      (preimage_mono (e.locus_subset b.smooth.1)).trans a
    have t : Dense (A.embed.val.base ⁻¹' Zᶜ) := by
      rw [preimage_compl]
      exact d.mono (compl_subset_compl.mpr c)
    obtain ⟨q,l,j⟩ := strict_stage h v b hn w e t
    exact ⟨q,l,.single j c⟩
  | comp r s ih il =>
    obtain ⟨C,t,l⟩ := f
    obtain ⟨q,e,g⟩ := ih t h p.1 w v u d a
    have c := g.over u d
    obtain ⟨j,e',g'⟩ := il l (r.manifold h) p.2 (t.maximum h w) (t.line h v)
      (analytic_preimage u q) c.dense (t.carrier_subset h e a)
    refine ⟨j ≫ q,?_,g.comp g'⟩
    rw [Category.assoc,e,← Category.assoc,e',Category.assoc]

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
