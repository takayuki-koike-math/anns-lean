module

public import ANNS.ChapterIII.FiberPeriodicModel
public import ANNS.ChapterIII.FiberPowerFactor

/-! # ANNS III.2.209 (246). Support of Laurent coefficients of a power pullback and injectivity on cohomology. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2930000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion.Line

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent Descent.Frame OrderedCech OrderedCech.Comparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Potentials.FlatLines
open ANNS.ChapterIII.UedaEstimate.Cech
open Filter ComplexTangent HolBundle
open UedaEstimate UedaEstimate.Cech UedaEstimate.Bundle Laurent
open scoped Bundle
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
open scoped ANNS.ChapterIII.SectionTopology
variable [T2Space X] [SecondCountableTopology X]
variable (h : P.IsUnitaryFlat) (r : Radial A)
variable {F G : P.I → P.I → X → ℂ → ℂ} {s : P.I → X → ℂ → ℂ}
variable (p : Represents P a)
variable {m : ℕ} (l : PlaneCover P)
open ANNS.NonnegativeCohomology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
open Kazama
attribute [local instance] oneScalars
variable (v : BaseBasis P l)
variable (hm : 0 < m) (t : Trivializes P u m) {n : ℤ}
variable [CompactSpace X] [ConnectedSpace X]
variable (ord : addOrderOf (line P) = m) {b : B.Pure 1} (k : Elliptic.CanonicalZero b)

include p h r t ord in
theorem power_support (d : ¬ (m : ℤ) ∣ n) (ψ : Space (powerImage A hm)) :
    expand A (Kazama.extend (Kazama.values A (powerPull A hm ψ))) n = 0 := by
  have e : addOrderOf (classOf (cover P) (adjust a u) (adjust_closed p.closed u)) = m := by
    rw [adjust_class (cover P) p.closed,p.order,ord]
  have H := Section.of_power B hm (t.normalized p h) (Kazama.analytic ψ)
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨i,hi⟩ := P.cover x
  have E : ∀ w ∈ A, Kazama.extend (Kazama.values _ ψ) (w^m) =
      Kazama.extend (Kazama.values A (powerPull A hm ψ)) w := by
    intro w hw
    rw [Kazama.extend_eq _ hw,powerPull_eval,Kazama.extend_eq _ (power_mem hm hw)]
    rfl
  rw [← expand_of_equal r (Kazama.analytic (powerPull A hm ψ))
    (g := fun w => Kazama.extend (Kazama.values _ ψ) (w^m)) E]
  exact H.support r (cover P) (adjust_closed p.closed u) e d i x hi

include h ord in
theorem functionClass_injective : Injective (functionClass P u r l v hm t) := by
  obtain ⟨a,p⟩ := represents h
  intro ψ φ e
  apply powerPull_injective A hm
  have E : expand A (Kazama.extend (Kazama.values A (powerPull A hm ψ))) =
      expand A (Kazama.extend (Kazama.values A (powerPull A hm φ))) := by
    funext n
    by_cases d : (m : ℤ) ∣ n
    · rw [← functionClass_coordinate P u h r p l v hm t d,e,
        functionClass_coordinate P u h r p l v hm t d]
    rw [power_support P u h r p hm t ord d,power_support P u h r p hm t ord d]
  apply Kazama.values_ext
  intro w
  have q := r.ext (Kazama.analytic (powerPull A hm ψ)) (Kazama.analytic (powerPull A hm φ))
    E w.property
  rwa [Kazama.extend_eq _ w.property,Kazama.extend_eq _ w.property] at q

end ANNS.ChapterIII.FiberExpansion.Line

