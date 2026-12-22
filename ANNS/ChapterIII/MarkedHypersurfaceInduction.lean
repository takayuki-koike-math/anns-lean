module

public import ANNS.ChapterIII.MarkedHypersurfaceTrace

/-! # ANNS III.2.71–72. Transverse descent for arbitrary coefficient traces, including components of the contact locus. -/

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

variable {W₁ W₂ V₂ : Set S.space} {f : M.ideal.object ⟶ S} {u : T ⟶ S}
    {U₂ : Set T.space} {s₁ : S ⟶ R}

/-- On the components where the trace vanishes identically, first use the
Cartier blowup. The new exceptional label and the remaining contact equation
still meet the old labels in normal crossings. -/
theorem CoefficientTransform.adapted_step [Fintype ι] (c : CoefficientTransform A n M C)
    (z : Boundary (augmented M.ideal.support ℱ))
    (w : AdaptedMaximal d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K := by
  obtain ⟨F,b,t,e,_,v⟩ := c.equation.remove_common c.manifold
    (analytic_locus c.manifold A.finite (n+1))
  have a := (centre_iff c.manifold A.finite b.smooth).mpr e
  have r : Respects R (M.ideal.support ∪ selected ℱ Finset.univ) F := c.respects_cartier z b e
  apply AdaptedResolution.blow b a r
  rw [← z.augmented_preimage c.equation b (c.along_contact a)]
  have u := c.up b a
  apply u.adapted_of_dense (z.augmented_up c.equation b _ r) w hd hc
  apply u.dense_restriction
  change (M.up b t).ideal.support ⊆ closure ((M.up b t).ideal.support \
    locus (A.up b a).ideal (n+1))
  rw [v]
  exact closure_mono fun _ hx => ⟨subset_closure hx,
    fun h => hx.2 (a.locus_up c.manifold A.finite b h)⟩

theorem CoefficientTransform.adapted_three [Fintype ι] (c : CoefficientTransform A n M C)
    (z : Boundary (augmented M.ideal.support ℱ))
    (hd : ∀ x, localDim R x ≤ 3) (hc : IsCompact K) :
    AdaptedResolution (M.ideal.support ∪ selected ℱ Finset.univ) A (n+1) K := by
  apply c.adapted_step (d := 2) z _ _ hc
  · rw [show ((2 : ℕ) : Dimension.Value) = 2 by simp]
    exact adapted_two
  simpa using hd

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
