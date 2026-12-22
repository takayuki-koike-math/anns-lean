import ANNS.ChapterIII.FlatFiberTensor

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
open CategoryTheory TopologicalSpace ANNS.ChapterIII
open ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Laurent
open ANNS.ChapterIII.FiberExpansion.Line
open scoped Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open Descent OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
open ANNS.ChapterIII.ComplexGeometry ComplexGeometry.AnalyticGeometry ComplexTangent
open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
variable {X : TopCat.{0}} {B : ComplexGeometry.Atlas X} {V : X → Type}
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
  [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)]
variable (P : HolBundle.Presentation B V 1)
variable {A D : Opens ℂ} {x : X} {w : ℂ}
variable (u : P.I → Torus) {z : Total V} {a : Edges P.U Torus}
variable {i j : P.I}
variable [T2Space X] [SecondCountableTopology X] (h : P.IsUnitaryFlat)
variable (p : Line.Represents P a) (r : Radial A) (q : Radial D)
variable {F G : P.I → P.I → X → ℂ → ℂ}
variable (f : Overlap.Cocycle B (adjust a u) A F) (g : Overlap.Cocycle B (adjust a u) A G)
attribute [local instance] Line.oneScalars

open ANNS.ChapterIII.Kazama
variable {m : ℕ} (l : PlaneCover P)
open scoped ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.SectionTopology.Cech
attribute [local instance] Scalar.models
variable (v : BaseBasis P l)

variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
variable (hm : 0 < m) (t : Trivializes P u m) (ord : addOrderOf (line P) = m)
open scoped TensorProduct
open OrderedCech.TopologicalComparison
variable [Finite P.I] (good : Good P.U)

include h k ord in
example : ProductFormula P u hm l t := product_formula P u h l hm t ord k

include h k ord good in
example : ∃ v : P.I → Torus, ∃ g : Trivializes P v m, ProductFormula P v hm l g :=
  product_of_good P h l hm ord k good

example (y : BaseOne B) (ψ : Space (powerImage A hm)) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := oneTopology P A
    equation_246 P u r l hm t h ord k (y ⊗ₜ[ℂ] ψ) = cup P l A y (t.pull hm r ψ) :=
  equation_246_pure P u h r l hm t ord k y ψ

example (d : D ≤ A) (x : BaseOne B ⊗[ℂ] Space (powerImage A hm)) :
    let _ := tensorTopology B (powerImage A hm)
    let _ := tensorTopology B (powerImage D hm)
    let _ := oneTopology P A
    let _ := oneTopology P D
    restrictOne P d (equation_246 P u r l hm t h ord k x) =
      equation_246 P u q l hm t h ord k (tensorRestrict B hm d x) :=
  equation_246_restrict P u h r l hm t ord k q d x

include h r l k good in
example (o : IsOfFinAddOrder (line P)) :
    let _ := oneTopology P A
    T2Space (HOne P A) ∧ ¬ FiniteDimensional ℂ (HOne P A) :=
  torsion_dimension P h r l k good o

include h l k good in
example {R : ℝ} (hr : 0 < R) (j : Bool) :
    let _ := oneTopology P (disc j R)
    T2Space (HOne P (disc j R)) ∧ ¬ FiniteDimensional ℂ (HOne P (disc j R)) ↔
      IsOfFinAddOrder (line P) :=
  separated_infinite_iff_torsion P h l k good j hr
