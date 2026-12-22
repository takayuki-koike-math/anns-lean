module

public import ANNS.ChapterIII.MarkedFixedExtensionSeparate

/-! # ANNS III.2.71–72. Resolve the joint ideal while preserving the original marked condition. -/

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

variable {t : Route q k}

open Monomial
variable {ℱ : ι → Set R.space} {ℰ : σ → Set T.space}

variable {U₀ : Set R.space} {ℋ : ι → Set R.space}

variable {Z₁ Z₂ W₁ W₂ Y₁ Y₂ : Set R.space} {p : ι}
variable {φ ψ χ : T ⟶ R} {Q Q' : Ideal (LocalRing T y)}
variable {f f' : S ⟶ T} {z : S.space} {H₂ C₁ : FiniteIdeal T}
    {B₁ : FiniteIdeal R} {V₂ : Set S.space}

variable {i₁ i₂ : S ⟶ R} {j₁ j₂ : L ⟶ T}
variable {Γ Λ : Comparisons R} {Δ₁ : Comparisons T}
variable {Y₀ : Set R.space}
variable {Φ : InvariantCondition}

def FixedJointStep (Φ : InvariantCondition) (δ : Dimension.Value) (k : ℕ)
    (Γ : Comparisons R) (W : Set R.space) (B : FiniteIdeal R) (n : ℕ) (K : Set R.space) : Prop :=
  ∀ {A M : FiniteIdeal R} {Y Z : Set R.space}, SimpleEquation M →
    FixedLabel Γ M.ideal.support Z → FixedExtension Γ Y k Z →
    Γ.Generated → Γ.Keeps A → Γ.Keeps M → Φ R Γ Y A n →
    (∀ x, localDim R x ≤ δ) → IsCompact K → 0 < n →
    W = M.ideal.support ∪ Z → B = A.joint n M →
    EquivariantResolution Γ W A n K

theorem SolvesFixed.joint_step (s : Stable Φ) (w : SolvesFixed Φ δ k)
    (u : EquivariantResolution Γ W₀ B n K) : FixedJointStep Φ δ k Γ W₀ B n K := by
  induction u with
  | @finish R Γ W K B n e =>
    intro A M Y Z t h v l j m p hd hc hn he hB
    subst W B
    rw [FiniteIdeal.joint_locus _ _ v.geometry.outer.simple.1.1.1 hn] at e
    exact w.after_separation s v l j p hd hc hn h.geometry.closed e
  | @shrink R T Γ W K B n i hi e _ ih =>
    intro A M Y Z t h v l j m p hd hc hn he hB
    subst W B
    apply EquivariantResolution.shrink i e
    have a := h.pull l i
    rw [← M.support_pull] at a
    refine ih (t.pull i) a (v.pull l i) (l.chart i) (j.pull l (.chart i)) (m.pull l (.chart i))
      (s.restrict p l v.inner j i) ?_ (compact_preimage_open i e hc) hn ?_ (A.joint_pull n M i)
    · intro y
      rw [← Dimension.open_eq i]
      exact hd _
    rw [M.support_pull,preimage_union]
  | @blow R T Γ W K F B n π b a c r _ ih =>
    intro A M Y Z t h v l j m p hd hc hn he hB
    subst W B
    have g := v.geometry.outer.simple.1.1.1
    obtain ⟨D,N,⟨u,rfl⟩,⟨a',rfl⟩,e⟩ := (Route.blow_follow b a).split_joint g hn
    have q : Respects R Z F := Respects.mono c subset_union_right
    apply EquivariantResolution.blow b u c r
    refine ih (t.up b g a') (h.up t m l b r a' q) (v.next l b r q)
      (l.blow g b r) (j.up l g b r u) (m.up l g b r a')
      (s.transform p l v.inner j b u (Respects.mono q v.geometry.subset) r) ?_
      (b.over.proper.isCompact_preimage hc) hn (h.geometry.total_up t b a').symm e
    intro y
    rw [(Route.blow b).localDim g y]
    exact hd _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
