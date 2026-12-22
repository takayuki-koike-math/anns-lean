module

public import ANNS.ChapterIII.MarkedLiftValuesRoute

/-! # ANNS III.2.71–72. Recognizing a lift for the composite of any finite sequence of further stages. -/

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

variable {O : Type} [CommRing O] [IsLocalRing O] {J₀ : Ideal O} {z₀ : O}
    {U₁ : Set R.space}

open Monomial Adapted
attribute [local instance] Form.immersion Panel.immersion
variable {a : Form R Z x m (n+1)}
    {z : S.space} {f f' : S ⟶ T} {Q₀ : Ideal (LocalRing S z)}

theorem Route.recognize_panel (c : Panel π y a) (h : Over π Z) (g : IsComplexSpace S)
    (r₀ : Route f k)
    (v : (f ≫ π).val.base z = a.map.val.base (c.down.val.base c.p))
    (u : Fin (m+(n+1)) → LocalRing S z)
    (q : RatioSystem c.key (ratioSlots c) u
      (chartTuple (f ≫ π) z a.map (c.down.val.base c.p) v))
    (e : ∀ j, S.germValue z (u j) = c.p.val j) :
    c.map.val.base c.p = f.val.base z := by
  have t := valueVector_tendsto g u
  rw [funext e] at t
  let _ := h.source.hausdorff
  apply chart_limit c.map c.p f (valueVector u) t (r₀.preimage_dense h.dense)
  filter_upwards [t.eventually (c.dom.isOpen.eventually_mem c.p.property),q.values,
    chartTuple_near (φ := f ≫ π) (a₀ := a.map) (p₁ := c.down.val.base c.p) v] with w hw hq hk
  obtain ⟨r,hr,he⟩ := hk
  let p : c.dom := ⟨_,hw⟩
  have l : (show a.domain from c.down.val.base p) = r := by
    apply Subtype.ext
    exact ((panel_values c p).project hq).trans he
  intro hoff
  exact ⟨p,rfl,away_injective h hoff ((c.point p).trans ((congrArg a.map.val.base l).trans hr))⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
