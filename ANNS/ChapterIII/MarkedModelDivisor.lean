module

public import ANNS.ChapterIII.MarkedSubmersion

/-! # ANNS III.2.71–72. A simple local equation is the reduced ideal of a smooth divisor -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2250000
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
variable {p : Ω}

variable {A B C H₁ : FiniteIdeal R} {D E F₁ : FiniteIdeal T} {G : FiniteIdeal S}
variable {h : IsComplexManifold R} {b : Stage π Z}
open AnalyticGeometry.Jacobian
variable {W : Opens Ω} {s : Sections (model Ω).space W}

variable {P : FiniteIdeal (model Ω)}

theorem zero_near (hp : p ∈ W)
    (e : ∀ y : W, P.atPoint y.val = Ideal.span {germAt (model Ω) y.property s}) :
    P.ideal.support =ᶠ[𝓝 p] zeros Ω (tuple (D := Ω) (fun _ : Fin 1 => s)) := by
  filter_upwards [W.isOpen.eventually_mem hp] with y hy
  rw [DefiningIdeal.mem_support]
  change P.atPoint y ≠ ⊤ ↔ tuple (D := Ω) (fun _ : Fin 1 => s) y.val = 0
  rw [e ⟨y,hy⟩,ne_eq,Ideal.span_singleton_eq_top]
  have t : Euclidean.extend W s y.val = 0 ↔ ¬ IsUnit (germAt (model Ω) hy s) := by
    rw [Euclidean.value hy]
    exact (model Ω).value_eq_zero (U := W) ⟨y,hy⟩ s
  exact ⟨fun h => funext fun i => t.mpr h,fun h => t.mp (congrFun h 0)⟩

theorem model_divisor (c : SimpleEquation P) (hp : p ∈ P.ideal.support) :
    (∃ k, DivisorAt (model Ω) P.ideal.support p k) ∧
      (vanishing (model Ω) P.ideal.support).atPoint p = P.atPoint p := by
  obtain ⟨W,hw,s,_,f⟩ := (line_iff.mpr c.invertible) p
  have a : P.atPoint p = Ideal.span {germAt (model Ω) hw s} := f ⟨p,hw⟩
  have g : germAt (model Ω) hw s ∈ P.atPoint p := a.ge (Ideal.mem_span_singleton_self _)
  have z := le_maximalIdeal (P.ideal.mem_support.mp hp) g
  have u : germAt (model Ω) hw s ∉ maximalIdeal (LocalRing (model Ω) p) ^ 2 := by
    intro e
    apply c.order p
    change P.atPoint p ≤ _ ^ 2
    rw [a,Ideal.span_singleton_le_iff_mem]
    exact e
  obtain ⟨k,hk,⟨l⟩⟩ := smooth_level hw z u
  have e := zero_near (P := P) (s := s) hw f
  refine ⟨⟨k,?_,(SmoothLocus.congr e).mpr l.smooth⟩,le_antisymm ?_ (supported P.ideal p)⟩
  · rw [← hk]
    exact model_pure _ _
  rw [vanishing_congr e]
  apply l.le _ (analytic_tuple _ hw)
  intro i hi
  change Oka.germAt (Euclidean.extend W s) p.val (Euclidean.analytic hw s) ∈ _
  rw [← Euclidean.atPoint hw]
  exact Ideal.mem_map_of_mem _ g

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
