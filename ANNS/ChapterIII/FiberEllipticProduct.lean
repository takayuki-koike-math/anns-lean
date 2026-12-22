module

public import ANNS.ChapterIII.FiberPeriodicDimension
public import ANNS.ChapterIII.FiberEllipticAlternatives

/-! # ANNS III.2.205 and III.2.209. One power function and simultaneous identifications of H⁰ and H¹ on all the radial domains. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2840000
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
open scoped TensorProduct
variable [Countable P.I] (q : Radial D) (d : D ≤ A)

open OrderedCech.TopologicalComparison
attribute [local instance] zeroScalars

def ProductFormula (hm : 0 < m) (l : PlaneCover P) (t : Trivializes P u m) : Prop :=
  (∀ z, P.total.Good (power P u m) z) ∧
  (∀ (A : Opens ℂ) (r : Radial A),
    let _ := zeroTopology P A
    ∃ e : Space (powerImage A hm) ≃L[ℂ] HZero P A,
      ∀ g y, evaluate P A (e g) y = Kazama.values _ g (t.map hm r y)) ∧
  ∃ E : ∀ (A : Opens ℂ), Radial A →
      let _ := tensorTopology B (powerImage A hm)
      let _ := oneTopology P A
      (BaseOne B ⊗[ℂ] Space (powerImage A hm)) ≃L[ℂ] HOne P A,
    (∀ (A : Opens ℂ) (r : Radial A) x ψ,
      let _ := tensorTopology B (powerImage A hm)
      let _ := oneTopology P A
      E A r (x ⊗ₜ[ℂ] ψ) = cup P l A x (t.pull hm r ψ)) ∧
    (∀ (A D : Opens ℂ) (r : Radial A) (q : Radial D) (d : D ≤ A) x,
      let _ := tensorTopology B (powerImage A hm)
      let _ := tensorTopology B (powerImage D hm)
      let _ := oneTopology P A
      let _ := oneTopology P D
      restrictOne P d (E A r x) = E D q (tensorRestrict B hm d x))

include h ord k in
theorem product_formula : ProductFormula P u hm l t := by
  refine ⟨t.good,?_,fun _ r => equation_246 P u r l hm t h ord k,?_,?_⟩
  · intro A r
    let _ := zeroTopology P A
    exact ⟨finiteIso h hm ord t r,finiteIso_apply h hm ord t r⟩
  · exact fun _ r => equation_246_pure P u h r l hm t ord k
  · exact fun _ _ r q d => equation_246_restrict P u h r l hm t ord k q d

include h ord k in
theorem product_of_good (g : Good P.U) :
    ∃ u : P.I → Torus, ∃ t : Trivializes P u m, ProductFormula P u hm l t := by
  obtain ⟨v,t⟩ := trivialization h (Sharp.connected_patch g) hm ord
  exact ⟨v,t,product_formula P v h l hm t ord k⟩

end ANNS.ChapterIII.FiberExpansion.Line
