module

public import ANNS.ChapterIII.MarkedDropAmbient

/-! # ANNS III.2.71–72. Removing the open part of the trace before descending in dimension -/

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

theorem CoefficientTransform.thin_first (c : CoefficientTransform A n M C) :
    ∃ (F : Set R.space) (b : Stage (𝟙 R) F) (a : AlongCenter A.ideal F (n+1))
      (N E : FiniteIdeal R), CoefficientTransform (A.up b a) n N E ∧
      Dense (E.pull N.ideal.inclusionMap).ideal.supportᶜ := by
  obtain ⟨F,b,t,e,_,v⟩ := c.equation.remove_common c.manifold
    (analytic_locus c.manifold A.finite (n+1))
  have a := (centre_iff c.manifold A.finite b.smooth).mpr e
  have u := c.up b a
  refine ⟨F,b,a,_,_,u,u.dense_restriction ?_⟩
  change (M.up b t).ideal.support ⊆ closure ((M.up b t).ideal.support \
    locus (A.up b a).ideal (n+1))
  rw [v]
  exact closure_mono fun _ hx => ⟨subset_closure hx,
    fun h => hx.2 (a.locus_up c.manifold A.finite b h)⟩

def ResolvesMarks (δ : Dimension.Value) : Prop :=
  ∀ {R : LocRingSpC} (_g : IsComplexManifold R) {A : FiniteIdeal R} {n : ℕ} {K : Set R.space},
    (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n → Dense A.ideal.supportᶜ → Drops A n K

theorem CleanMaximal.marks (w : CleanMaximal δ) : ResolvesMarks δ := by
  intro R g A n K hd hc hn ha
  apply CleanNear.drops (h := g) (Z := ∅)
  exact Threshold.MaximalCase.geometric (δ := δ) (CleanMaximal.labelled w) (simple_empty g)
    hd hc hn (fun x _ => stalk_ne_bot ha (A.ideal.finite_iff.mp A.finite x))

theorem CoefficientTransform.induction_step (c : CoefficientTransform A n M C)
    (w : ResolvesMarks d) (hd : ∀ x, localDim R x ≤ ↑(d+1)) (hc : IsCompact K) :
    Drops A (n+1) K := by
  obtain ⟨F,b,a,N,E,u,v⟩ := c.thin_first
  apply Drops.prepend (r := .blow b) True.intro (Route.blow_follow b a)
  apply u.drops
  exact w u.space (u.equation.dim_le u.manifold hd)
    (N.ideal.presentation.closed.isProperMap.isCompact_preimage hc) (factorial_pos _) v

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
