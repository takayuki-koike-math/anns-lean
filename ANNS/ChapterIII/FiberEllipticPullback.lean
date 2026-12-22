module

public import ANNS.ChapterIII.FiberPullModel

/-! # ANNS III.2 after Proposition 209. TVS pullback isomorphism and exact restriction formula in the non-torsion case. -/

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

include k ht r

theorem shrink_pull (q : Radial D) (d : Overlap.Inside A D (alpha P h)) (z : HOne P A) :
    restrictOne P d.1 z = pullBase P l D (constantTerm P u h r p l z) := by
  rw [← pull_restrict P l d.1]
  exact (term_eq_after P u h r p l k ht d q z _).mpr (term_pull P u h r p l _).symm

theorem image_shrink (q : Radial D) (d : Overlap.Inside A D (alpha P h)) :
    range (restrictOne P d.1) = range (pullBase P l D) := by
  ext y
  constructor
  · rintro ⟨z,rfl⟩
    obtain ⟨a,t⟩ := represents h
    exact ⟨_,(shrink_pull P 0 h r t l k ht q d z).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨_,pull_restrict P l d.1 x⟩

include H in
theorem pull_onto : Surjective (pullBase P l A) := by
  obtain ⟨a,t⟩ := represents h
  intro z
  refine ⟨constantTerm P 0 h r t l z,?_⟩
  exact (term_eq P 0 h r t l k ht H _ z).mpr (term_pull P 0 h r t l _)

variable [Countable P.I]

def ellipticIso (k : Elliptic.CanonicalZero b) (ht : ¬ IsOfFinAddOrder (line P))
    (H : Overlap.Inside A A (alpha P h)) :
    let _ := oneTopology P A
    BaseOne B ≃L[ℂ] HOne P A :=
  pullIso P l h r (base_basis P l k).some (pull_onto P h r l k ht H)

theorem ellipticIso_apply (x : BaseOne B) :
    let _ := oneTopology P A
    ellipticIso P h r l k ht H x = pullBase P l A x :=
  pullIso_apply P h r l _ _ x

theorem ellipticIso_symm (z : HOne P A) :
    let _ := oneTopology P A
    (ellipticIso P h r l k ht H).symm z = constantTerm P u h r p l z :=
  pullIso_symm P u h r p l _ _ z

theorem ellipticIso_restrict (q : Radial D) (i : D ≤ A)
    (H' : Overlap.Inside D D (alpha P h)) (x : BaseOne B) :
    let _ := oneTopology P A
    let _ := oneTopology P D
    restrictOne P i (ellipticIso P h r l k ht H x) = ellipticIso P h q l k ht H' x := by
  let _ := oneTopology P A
  let _ := oneTopology P D
  rw [ellipticIso_apply,ellipticIso_apply]
  exact pull_restrict P l i x

end ANNS.ChapterIII.FiberExpansion.Line

