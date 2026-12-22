module

public import ANNS.ChapterIII.MarkedExtensionAway

/-! # ANNS III.2.71–72. Keep track of the hypersurface, residual boundary and marked condition at every stage. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 4400000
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

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}

variable {Φ : MarkedCondition}

/-- Consume an adapted solution of the joint ideal. While following that
solution, the hypersurface and the residual collection stay separated as
labels, and the marked condition is transported on the inner boundary. -/
def JointStep (Φ : MarkedCondition) (δ : Dimension.Value) (k : ℕ)
    (R : LocRingSpC) (W : Set R.space) (B : FiniteIdeal R) (n : ℕ) (K : Set R.space) : Prop :=
  ∀ {A M : FiniteIdeal R} {Y Z : Set R.space}, SimpleEquation M →
    TransverseLabel R M.ideal.support Z → BoundaryExtension R Y k Z →
    Φ R Y A n → (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
    W = M.ideal.support ∪ Z → B = A.joint n M →
    AdaptedResolution W A n K

theorem SolvesWith.joint_step (s : Preserved Φ) (w : SolvesWith Φ δ k)
    (u : AdaptedResolution W₀ B n K) : JointStep Φ δ k R W₀ B n K := by
  induction u with
  | @finish R W K B n e =>
    intro A M Y Z t h v p hd hc hn he hB
    subst W B
    rw [FiniteIdeal.joint_locus _ _ v.outer.simple.1.1.1 hn] at e
    exact w.after_separation s v p hd hc hn h.closed e
  | @shrink R T W K B n i hi e _ ih =>
    intro A M Y Z t h v p hd hc hn he hB
    subst W B
    apply AdaptedResolution.shrink i e
    have a := h.pull i
    rw [← M.support_pull] at a
    refine ih (t.pull i) a (v.pull i) (s.restrict p v.inner i) ?_
      (compact_preimage_open i e hc) hn ?_ (A.joint_pull n M i)
    · intro y
      rw [← Dimension.open_eq i]
      exact hd _
    rw [M.support_pull,preimage_union]
  | @blow R T W K F B n π b a c _ ih =>
    intro A M Y Z t h v p hd hc hn he hB
    subst W B
    have g := v.outer.simple.1.1.1
    obtain ⟨D,N,⟨u,rfl⟩,⟨l,rfl⟩,e⟩ := (Route.blow_follow b a).split_joint g hn
    have q : Respects R Z F := Respects.mono c subset_union_right
    apply AdaptedResolution.blow b u c
    refine ih (t.up b g l) (h.up t b l q) (v.next b q)
      (s.transform p v.inner b u (Respects.mono q v.subset)) ?_
      (b.over.proper.isCompact_preimage hc) hn (h.total_up t b l).symm e
    intro y
    rw [(Route.blow b).localDim g y]
    exact hd _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
