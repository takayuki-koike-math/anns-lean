module

public import ANNS.ChapterIII.MarkedDivisorWindow

/-! # ANNS III.2.71–72. A smooth sheet in a normal crossing chart is one of its coordinate planes -/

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

theorem plane_product (p : Ω) (s : Finset (Fin m))
    (e : ∀ᶠ q in 𝓝 p, q ∈ B₀ → ∃ i ∈ s, q.val i = p.val i) :
    ∏ i ∈ s, parameter p i ∈ (vanishing (model Ω) B₀).atPoint p := by
  have g := example_2_31_i (example_2_3_domain Ω)
  have t : setGerm (model Ω) p B₀ ≤ setGerm (model Ω) p (Along.zeros (reduced p s)) := by
    apply set_le.mpr
    filter_upwards [e] with q hq
    exact fun h => (reduced_zeros _ _ _).mpr (hq h)
  have v := germ_antitone (R := model Ω) p t
  rw [germIdeal_eq,germIdeal_eq,zeros_ideal g,reduced_germ] at v
  exact v (Ideal.le_radical (Ideal.mem_span_singleton_self _))

theorem plane_equation (p : Ω) (s : Finset (Fin m))
    (e : ∀ᶠ q in 𝓝 p, q ∈ B₀ → ∃ i ∈ s, q.val i = p.val i)
    (w : SmoothLocus.At (model Ω) B₀ p k)
    (b : Modules.Invertible (vanishing (model Ω) B₀).asModule) :
    ∃ j ∈ s, (vanishing (model Ω) B₀).atPoint p = Ideal.span {parameter p j} := by
  have g := example_2_3_domain Ω
  let _ := ((corollary_2_5 g).2 p).2.1
  obtain ⟨t,ht,a⟩ := (line_iff.mpr b).generator p
  have hp := w.prime
  rw [germIdeal_eq,a] at hp
  have u : Prime t := (Ideal.span_singleton_prime (nonZeroDivisors.ne_zero ht)).mp hp
  have v := plane_product p s e
  rw [a,Ideal.mem_span_singleton] at v
  obtain ⟨j,hj,hd⟩ := (u.dvd_finsetProd_iff _).mp v
  exact ⟨j,hj,a.trans (Ideal.span_singleton_eq_span_singleton.mpr
    (u.irreducible.associated_of_dvd (Crossings.prime p j).irreducible hd))⟩

theorem plane_near (p : Ω) (j : Fin m) (a : AnalyticSubset (model Ω) B₀)
    (e : (vanishing (model Ω) B₀).atPoint p = Ideal.span {parameter p j}) :
    ∀ᶠ q in 𝓝 p, q ∈ B₀ ↔ q.val j = p.val j := by
  have g := example_2_31_i (example_2_3_domain Ω)
  have v : setGerm (model Ω) p B₀ =
      setGerm (model Ω) p (Along.zeros (reduced p {j})) := by
    apply eq_of_ideals g (analytic_all.mp a p) (analytic_all.mp (analytic_zeros (reduced p {j})) p)
    rw [germIdeal_eq,germIdeal_eq,e,zeros_ideal g,reduced_germ,Finset.prod_singleton,
      ((Ideal.span_singleton_prime (Crossings.prime p j).ne_zero).mpr
        (Crossings.prime p j)).radical]
  filter_upwards [setGerm_eq.mp v] with q hq
  exact hq.trans ((reduced_zeros p q {j}).trans (by simp))


end Divisorial

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked
