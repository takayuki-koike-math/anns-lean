module

public import ANNS.ChapterIII.MarkedLiftValuesIdeal

/-! # ANNS III.2.71–72. Compatibility of the coordinates of an immersion with those of its projection. -/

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

variable (c : Panel π y a) (w : f.val.base z = c.map.val.base c.p)
    (v : (f ≫ π).val.base z = a.map.val.base (c.down.val.base c.p))

theorem inCoordinates_down :
    (inCoordinates f z c.map c.p w).comp
      ((Pullback.sharp c.down c.p).comp (Pullback.sharp a.map (c.down.val.base c.p))) =
    pointMap (f ≫ π) z v := by
  have e := pointMap_equal (T := model c.dom) (R := R) (y := c.p) c.comm (c.point c.p) rfl
  rw [pointMap_comp c.map π c.p rfl (c.point c.p),pointMap_self c.map,
    pointMap_self (c.down ≫ a.map),sharp_comp] at e
  rw [← e,← RingHom.comp_assoc,inCoordinates_comm,← pointMap_comp]

theorem chartTuple_down (j : Fin (m+(n+1))) :
    inCoordinates f z c.map c.p w (Pullback.sharp c.down c.p
      (variableGerm (Ω := a.domain) (c.down.val.base c.p) j)) =
        chartTuple (f ≫ π) z a.map (c.down.val.base c.p) v j := by
  rw [← chart_read a.map (c.down.val.base c.p) j]
  exact DFunLike.congr_fun (inCoordinates_down c w v)
    (chartGerm a.map (a.map.val.base (c.down.val.base c.p))
      ⟨c.down.val.base c.p,trivial,rfl⟩ j)

theorem panel_tuple :
    RatioSystem c.key (ratioSlots c) (chartTuple f z c.map c.p w)
      (chartTuple (f ≫ π) z a.map (c.down.val.base c.p) v) := by
  have t := (panel_germs c c.p).map (inCoordinates f z c.map c.p w)
  have hu : inCoordinates f z c.map c.p w ∘ variableGerm c.p = chartTuple f z c.map c.p w :=
    funext (inCoordinates_variable _ _ _ _ _)
  have hv : inCoordinates f z c.map c.p w ∘
      (Pullback.sharp c.down c.p ∘ variableGerm (Ω := a.domain) (c.down.val.base c.p)) =
      chartTuple (f ≫ π) z a.map (c.down.val.base c.p) v := funext (chartTuple_down c w v)
  rwa [hu,hv] at t

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
