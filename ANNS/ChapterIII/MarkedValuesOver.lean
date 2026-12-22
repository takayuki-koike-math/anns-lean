module

public import ANNS.ChapterIII.MarkedValuesLimit

/-! # ANNS III.2.71–72. Point recognition over a modification by coordinate limits away from the exceptional locus. -/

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

theorem away_injective (h : Over π Z) {q r : T.space} (v : π.val.base r ∉ Z)
    (e : π.val.base q = π.val.base r) : q = r := by
  let u : above π h.analytic := ⟨q,show π.val.base q ∉ Z from e.symm ▸ v⟩
  let w : above π h.analytic := ⟨r,v⟩
  have t : (Modification.incl π h.analytic ≫ π).val.base u =
      (Modification.incl π h.analytic ≫ π).val.base w := e
  exact congrArg Subtype.val (show u = w from h.open_comp.base_open.injective t)

theorem chart_limit_over (h : Over π Z) (a : model Ω ⟶ T) (p : Ω)
    (f : S ⟶ T) [hf : LocallyRingedSpace.IsOpenImmersion f.val]
    {z : S.space} (s : S.space → H m) (v : Tendsto s (𝓝 z) (𝓝 p.val))
    (e : ∀ᶠ w in 𝓝 z, ∃ q : Ω, s w = q.val ∧
      π.val.base (a.val.base q) = π.val.base (f.val.base w)) :
    a.val.base p = f.val.base z := by
  let _ := h.source.hausdorff
  apply chart_limit a p f s v (h.dense.preimage hf.base_open.isOpenMap)
  filter_upwards [e] with w hw
  intro hq
  obtain ⟨q,t,r⟩ := hw
  exact ⟨q,t,away_injective h hq r⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
