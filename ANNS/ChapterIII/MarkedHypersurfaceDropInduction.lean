module

public import ANNS.ChapterIII.MarkedHypersurfaceDropBound

/-! # ANNS III.2.71–72. Finite smoothing of a principal support by decreasing maximum order. -/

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

variable {W₀ : Set A.carrierSpace.space} {X₀ : Set D.carrierSpace.space}
open Monomial.Separation

theorem MaximalOrder.smooth_carrier (m : MaximalOrder A.ideal (n+1))
    (h : IsComplexManifold R) (v : Modules.Invertible A.ideal.asModule)
    (u : AnalyticSubset A.carrierSpace W₀) (d : Dense W₀ᶜ) (hc : IsCompact W₀)
    (a : A.embed.val.base ⁻¹' locus A.ideal 2 ⊆ W₀) :
    ∃ (S : LocRingSpC) (q : S ⟶ A.carrierSpace) (k : ℕ), IsComplexManifold S ∧
      Steps q W₀ k := by
  induction n generalizing R with
  | zero =>
    exact ⟨_,_,0,FiniteIdeal.carrier_smooth h v m,
      Steps.identity (A.carrier_complex h) (A.carrier_reduced h) W₀⟩
  | succ n ih =>
    have t : 2 ≤ n+1+1 := by omega
    obtain ⟨T,π,k,r,p,D,f,e⟩ := m.clear_compact h (Nat.succ_pos _)
      (FiniteIdeal.compact_locus h hc a t)
    obtain ⟨q,l,s⟩ := f.strict_steps h p (Nat.succ_pos _) m v u d
      ((preimage_mono (locus_anti A.ideal t)).trans a)
    have b := s.over u d
    have y : D.embed.val.base ⁻¹' locus D.ideal 2 ⊆ q.val.base ⁻¹' W₀ := by
      intro x hx
      apply a
      change A.embed.val.base (q.val.base x) ∈ locus A.ideal 2
      rw [map_comp _ _ l x]
      exact f.order_two h (Nat.succ_pos _) hx
    have z : MaximalOrder D.ideal (n+1) := eq_empty_iff_forall_notMem.mp e
    obtain ⟨L,j,k',g,w⟩ := ih z (r.manifold h) (f.line h v) (analytic_preimage u q)
      b.dense (b.proper.isCompact_preimage hc) y
    exact ⟨L,j ≫ q,k+k',g,s.comp w⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
