module

public import ANNS.ChapterIII.MarkedValuesProduct

/-! # ANNS III.2.71–72. Values of pulled-back local functions and convergence of finite coordinate vectors. -/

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

theorem valueNear_map (φ : T ⟶ R) (y : T.space) (e : φ.val.base y = x)
    (u : LocalRing R x) :
    ∀ᶠ z in 𝓝 y, valueNear (pointMap φ y e u) z = valueNear u (φ.val.base z) := by
  subst x
  let a := representativeAt u
  let W := pre φ a.domain
  have hy : y ∈ W := a.here
  let s := read φ (show W ≤ pre φ a.domain from le_rfl) a.sectionOn
  have he : germAt T hy s = pointMap φ y rfl u := by
    dsimp only [s]
    rw [germ_read,pointMap_self,a.germ]
  have t : Tendsto φ.val.base (𝓝 y) (𝓝 (φ.val.base y)) :=
    φ.val.base.hom.continuous.continuousAt
  filter_upwards [W.isOpen.mem_nhds hy,valueNear_section hy s he,
    t.eventually (valueNear_section a.here a.sectionOn a.germ)] with z hz b c
  rw [b hz,c hz]
  dsimp only [s]
  rw [germ_read,Cartier.Puncture.sharp_residue]

def valueVector (s : Fin m → LocalRing R x) (z : R.space) : H m :=
  fun j => valueNear (s j) z

theorem valueVector_tendsto (h : IsComplexSpace R) (s : Fin m → LocalRing R x) :
    Tendsto (valueVector s) (𝓝 x) (𝓝 (fun j => R.germValue x (s j))) := by
  apply tendsto_pi_nhds.mpr
  intro i
  change Tendsto (valueNear (s i)) (𝓝 x) (𝓝 (R.germValue x (s i)))
  simpa only [valueNear_at] using (show Tendsto (valueNear (s i)) (𝓝 x)
    (𝓝 (valueNear (s i) x)) from valueNear_continuous h (s i))

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
