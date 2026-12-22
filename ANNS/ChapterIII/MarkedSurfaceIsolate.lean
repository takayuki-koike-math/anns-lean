module

public import ANNS.ChapterIII.MarkedSurfaceHigher

/-! # ANNS III.2.71–72. On a surface the higher part is a closed discrete set of points -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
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

theorem higher_point (g : IsComplexManifold R) (w : Smooth R Z)
    (hd : localDim R x ≤ 2) (he : Dense Zᶜ) (hx : x ∈ higher R Z) :
    g.chart.dimension x = 1+1 ∧ Z =ᶠ[𝓝 x] ({x} : Set R.space) := by
  let p : (vanishing R Z).base := ⟨x,(support_vanishing w.1).ge hx.1⟩
  let t := smooth_object g w
  have v : localDim (vanishing R Z).object p + 1 ≤ localDim R x :=
    RegularIntegration.closed_drop (example_2_31_i g) w.1 he p
  rw [local_modeled t.chart,local_modeled g.chart,← Nat.cast_succ] at v
  rw [local_modeled g.chart] at hd
  have v' : t.chart.dimension p + 1 ≤ g.chart.dimension x := by exact_mod_cast v
  have d : g.chart.dimension x ≤ 2 := by exact_mod_cast hd
  have u : g.chart.dimension x - t.chart.dimension p ≠ 1 := by
    rw [← codim_chart g w p]
    exact hx.2
  have hh : t.chart.dimension p = 0 := by omega
  refine ⟨by omega,?_⟩
  have hp := (zero_iff_isolated (example_2_31_i t) p).mp (by
    rw [local_modeled t.chart,hh,Nat.cast_zero])
  obtain ⟨V,hV,e⟩ := isOpen_induced_iff.mp hp
  have hxV : x ∈ V := show p ∈ Subtype.val ⁻¹' V from e.ge (mem_singleton p)
  filter_upwards [hV.mem_nhds hxV] with y hy
  refine ⟨fun hy' => ?_,fun h => (show y = x from h).symm ▸ hx.1⟩
  let q : (vanishing R Z).base := ⟨y,(support_vanishing w.1).ge hy'⟩
  have hq : q = p := e.le (show q ∈ Subtype.val ⁻¹' V from hy)
  exact congrArg Subtype.val hq

theorem higher_finite (g : IsComplexManifold R) (w : Smooth R Z)
    (hd : ∀ x, localDim R x ≤ 2) (he : Dense Zᶜ) (hc : IsCompact K) :
    (K ∩ higher R Z).Finite := by
  apply finite_along (higher_closed g w) hc
  intro x hx
  apply isolate_of_eventually hx.2
  filter_upwards [(higher_point g w (hd x) he hx.2).2] with y hy
  exact fun hz => hy.mp hz.1

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
