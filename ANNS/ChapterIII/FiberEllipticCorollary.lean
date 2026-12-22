module

public import ANNS.ChapterIII.FiberEllipticPullback
public import ANNS.ChapterIII.FiberSharpTheorems

/-! # ANNS III.2 after Proposition 209. Disc and punctured disc alternatives and the entire-domain pullback. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2710000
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
variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
variable (ht : ¬ IsOfFinAddOrder (line P))
variable (H : Overlap.Inside A A (alpha P h))

open Sharp OrderedCech.TopologicalComparison

variable {R S : ℝ}
variable (j : Bool) (hr : 0 < R)
variable [Countable P.I]

def regularIso (k : Elliptic.CanonicalZero b) (ht : ¬ IsOfFinAddOrder (line P))
    (e : alpha P h = 1) :
    let _ := oneTopology P A
    BaseOne B ≃L[ℂ] HOne P A :=
  ellipticIso P h r l k ht (by rw [e];exact Overlap.Inside.full r)

def entireIso (k : Elliptic.CanonicalZero b) (ht : ¬ IsOfFinAddOrder (line P))
    (e : 0 < alpha P h) :
    let _ := oneTopology P ⊤
    BaseOne B ≃L[ℂ] HOne P ⊤ :=
  ellipticIso P h Laurent.plane l k ht (Overlap.Inside.plane e)

def starIso (k : Elliptic.CanonicalZero b) (ht : ¬ IsOfFinAddOrder (line P))
    (e : 0 < alpha P h) :
    let _ := oneTopology P starPlane
    BaseOne B ≃L[ℂ] HOne P starPlane :=
  ellipticIso P h Laurent.punctured l k ht (Overlap.Inside.punctured e)

include k ht r l in
theorem regular_dimension (e : alpha P h = 1) :
    let _ := oneTopology P A
    T2Space (HOne P A) ∧ FiniteDimensional ℂ (HOne P A) ∧ Module.finrank ℂ (HOne P A) = 1 := by
  let _ := oneTopology P A
  obtain ⟨v⟩ := base_basis P l k
  let a := v.basis.symm.trans (regularIso P h r l k ht e)
  exact ⟨a.symm.toHomeomorph.isEmbedding.t2Space,
    FiniteDimensional.of_injective a.symm.toLinearEquiv.toLinearMap a.symm.injective,
    a.symm.toLinearEquiv.finrank_eq.trans (Module.finrank_self ℂ)⟩

omit [Countable P.I] in
include k ht hr in
theorem shrink_disk (hs : 0 < S) (d : S ≤ alpha P h * R) (z : HOne P (disc j R)) :
    restrictOne P (Overlap.Inside.disk j hr hs (alpha_bounds P h ht).2 d).1 z =
      pullBase P l (disc j S) (constantTerm P u h (Laurent.disk j hr) p l z) :=
  shrink_pull P u h (Laurent.disk j hr) p l k ht (Laurent.disk j hs)
    (Overlap.Inside.disk j hr hs (alpha_bounds P h ht).2 d) z

end ANNS.ChapterIII.FiberExpansion.Line

