module

public import ANNSUedaBridge.GermTrichotomy

/-! # ANNS IV.3.4. The split map to the base and the nonzero formally invisible class. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 620000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
open ANNS.ChapterIII ANNS.ChapterIII.FiberExpansion ANNS.ChapterIII.FiberExpansion.Line
namespace LinearTube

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

open OrderedCech.TopologicalComparison
variable [CompactSpace X] [ConnectedSpace X] {b : B.Pure 1} (k : Elliptic.CanonicalZero b)
    (hn : ¬ IsOfFinAddOrder (line P)) (hp : 0 < alpha P h)

variable [Finite P.I] (g : Good P.U)

omit [Finite P.I] in
include k hn in
theorem positive_fiber (i : ℕ) (x : HOne P (stageDisc i)) {n : ℤ} (hn' : n ≠ 0) :
    Line.coeff P u h (radial i) p l x n = 0 :=
  (equation_241 P u p k hn hn').elim _ _

include k in
theorem split :
    Continuous (zeroTerm P u h p l) ∧ Surjective (zeroTerm P u h p l) ∧
      Continuous (liftBase P l) ∧ LeftInverse (zeroTerm P u h p l) (liftBase P l) := by
  let w := (base_basis P l k).some
  exact ⟨zeroTerm_continuous P u h p l w,fun y => ⟨_,left_inv P u h p l y⟩,
    liftBase_continuous P h l w,left_inv P u h p l⟩

include k in
/-- In particular no nonzero element of the closure can have a nonzero
degree-zero coefficient. -/
theorem small (x : Germ P) (hx : x ∈ closure ({0} : Set (Germ P))) :
    zeroTerm P u h p l x = 0 := by
  have c := (split P u h p l k).1
  have b : ({0} : Set (Germ P)) ⊆
      (zeroTerm P u h p l) ⁻¹' ({0} : Set (BaseOne B)) := singleton_subset_iff.mpr (map_zero _)
  let _ : T2Space (BaseOne B) := (base_basis P l k).some.basis.symm.toHomeomorph.t2Space
  exact closure_minimal b (isClosed_singleton.preimage c) hx

include k hn g in
theorem nonzero_kernel (he : alpha P h = 0) :
    ∃ x : Germ P,x ≠ 0 ∧ x ∈ closure ({0} : Set (Germ P)) ∧ zeroTerm P u h p l x = 0 := by
  obtain ⟨x,z,hx⟩ := critical P h hn g he
  exact ⟨x,z,hx,small P u h p l k _ hx⟩

include k hn g in
theorem separated_iff :
    Injective (zeroTerm P u h p l) ↔ T2Space (Germ P) := by
  rw [(non_torsion P h l k hn g).1]
  constructor
  · intro a
    rcases (alpha_bounds P h hn).1.eq_or_lt with e|e
    · obtain ⟨x,z,_,q⟩ := nonzero_kernel P u h p l k hn g e.symm
      exact (z (a (q.trans (map_zero _).symm))).elim
    exact e
  intro w
  exact (show LeftInverse (liftBase P l) (zeroTerm P u h p l) from
    right_inv P u h p l k hn w).injective

end LinearTube
end
end ANNS.ChapterIV.JetTopology
