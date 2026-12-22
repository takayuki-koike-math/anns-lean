module

public import ANNS.ChapterIII.MarkedDivisorDistinct

/-! # ANNS III.2.71–72. From simple crossing supports to simultaneous labelled coordinate charts -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1950000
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

namespace Divisorial
open ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Principal
open Cartier.Twist
variable {P Q : Weil.Component R} {L₁ L₂ : Weil.Divisor R}
    {f g : Along.Family R}
variable {c : ι ↪ Weil.Component R}
open Monomial
variable {W : Set R.space}
open Branches
attribute [local instance] Patch.immersion
variable {p : Ω} {s₀ : Finset (Fin m)} {a₀ : Patch R x}
    {i : model Ω ⟶ R} {B₀ : Set (model Ω).space}
variable [Fintype ι]

theorem translated_axes {D : ι → Set R.space} (hc : ∀ i, IsClosed (D i))
    (i : model Ω ⟶ R) [LocallyRingedSpace.IsOpenImmersion i.val]
    (p : Ω) (hp : i.val.base p = x) (s : through D x ↪ Fin m)
    (v : ∀ j : through D x, ∀ᶠ q in 𝓝 p, i.val.base q ∈ D j.val ↔
      q.val (s j) = p.val (s j)) : Nonempty (Axes D x) := by
  obtain ⟨B,g,o,hg,_,he,w,e⟩ := reframe p (Equiv.refl (Fin m)) (eventually_all.mpr v)
  let _ := comp_open g i
  apply axes_of_local hc (g ≫ i) o ((congrArg i.val.base he).trans hp) s
  intro j
  apply Eventually.of_forall
  intro q
  refine (w q j).trans ?_
  rw [e]
  simp

theorem axes (z : Normal R Z) (hc : ∀ j, (c j).val ⊆ Z)
    (b : ∀ j, Smooth R (c j).val) (x : R.space) :
    Nonempty (Axes (labels c) x) := by
  have h := z.1.1
  have t (i : ι) : IsClosed (labels c i) := (c i).closed
  by_cases hx : x ∈ Z
  · obtain ⟨a,s,_,w⟩ := z.2 x hx
    have hp (i : through (labels c) x) : a.i.val.base a.center ∈ (c i.val).val :=
      a.atCenter.symm ▸ (show x ∈ (c i.val).val from i.property)
    choose j _ e v using fun i : through (labels c) x => slot w (b i.val) (hc i.val) h (hp i)
    have l : Function.Injective j := by
      intro i k he
      apply Subtype.ext
      apply c.injective
      apply local_coincidence h (hp i)
      rw [e i,e k,he]
    exact translated_axes t a.i a.center a.atCenter ⟨j,l⟩ v
  let a := h.chart.patches x
  have u (i : through (labels c) x) : False := hx (hc i.val i.property)
  let s : through (labels c) x ↪ Fin a.dim := ⟨fun i => (u i).elim,fun i => (u i).elim⟩
  exact axes_of_local t a.i a.center a.atCenter s (fun i => (u i).elim)

theorem boundary (z : Simple R Z) (c : ι ↪ Weil.Component R)
    (hc : ∀ j, (c j).val ⊆ Z) : Boundary (labels c) := by
  apply of_axes z.1.1.1
  exact axes z.1 hc fun j =>
    ⟨(c j).property.1,z.2 _ (is_component z.1.1 (c j) (hc j))⟩


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
