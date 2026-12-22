module

public import ANNS.ChapterIII.MarkedValuesChart

/-! # ANNS III.2.71–72. Recognizing a point from limits of coordinates on any dense set. -/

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
open Branches Monomial.Parameters
variable {X₀ : Type} [TopologicalSpace X₀] {M₀ : Atlas X₀} {p₀ : X₀}
    {Ω₀ : Opens (H (n+1))} {o : Ω₀}
    {s₀ t₀ : Fin (n+1) → LocalRing R x}

variable {a₀ : model Ω ⟶ R} {p₁ p₂ : Ω}

variable {u₀ v₀ : LocalRing R x}

/-- At a limit in a chart, comparison on a dense subset suffices to recognize
the limiting point. The vector is allowed to leave the chart away from y. -/
theorem chart_limit [T2Space R.space] (a : model Ω ⟶ R) (p : Ω)
    (φ : T ⟶ R) (s : T.space → H m) (hy : Tendsto s (𝓝 y) (𝓝 p.val))
    (v : Dense Y) (e : ∀ᶠ z in 𝓝 y, z ∈ Y →
      ∃ q : Ω, s z = q.val ∧ a.val.base q = φ.val.base z) :
    a.val.base p = φ.val.base y := by
  let f : T.space → Ω := fun z => if h : s z ∈ Ω then ⟨s z,h⟩ else p
  have g : Tendsto f (𝓝 y) (𝓝 p) := by
    apply tendsto_subtype_rng.mpr
    apply hy.congr'
    filter_upwards [hy.eventually (Ω.isOpen.eventually_mem p.property)] with z hz
    simp only [f,dite_eq_left (show s z ∈ Ω from hz)]
  have r : Tendsto (a.val.base ∘ f) (𝓝 y) (𝓝 (a.val.base p)) :=
    a.val.base.hom.continuous.continuousAt.tendsto.comp g
  have t : Tendsto φ.val.base (𝓝 y) (𝓝 (φ.val.base y)) := φ.val.base.hom.continuous.continuousAt
  let _ := mem_closure_iff_nhdsWithin_neBot.mp (v y)
  apply tendsto_nhds_unique_of_eventuallyEq (X := R.space) (r.mono_left (nhdsWithin_le_nhds (s := Y)))
    (t.mono_left nhdsWithin_le_nhds)
  filter_upwards [mem_nhdsWithin_of_mem_nhds e,self_mem_nhdsWithin] with z hz hw
  obtain ⟨q,hq,h⟩ := hz hw
  have gq : f z = q := by simp only [f,hq,dite_eq_left q.property]
  exact (congrArg a.val.base gq).trans h

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
