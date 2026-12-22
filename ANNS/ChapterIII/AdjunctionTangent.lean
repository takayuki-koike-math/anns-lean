module

public import ANNS.ChapterIII.AdjunctionSection

/-! # ANNS III.2.145 and Exercise III.3(i). Tangent vectors annihilate the first derivative of the section -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.ChapterII.SheafModules
open OrderedCech OrderedCech.Comparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open Descent
variable {R : LocRingSpC}


open scoped Manifold ContDiff
open HolBundle HolBundle.Line
variable {X Y : TopCat.{0}} {A : ComplexGeometry.Atlas X} {B : ComplexGeometry.Atlas Y}
    {F : Y → X}

open Atlas
variable (a : A.Pure 2) (b : B.Pure 1) (F : Y → X)
    (L : HolBundle.Object A 1) (s : ∀ x,L.V x)

/-- Only along the parametrized curve. No choice of transverse vector or splitting. -/
structure RegularZero : Prop where
  immersion : B.Immersion A F
  good : ∀ x,L.data.Good s x
  zero : ∀ y,s (F y) = 0
  simple : ∀ y,normalForm L a s (F y) (L.data.cover (F y)).choose (F y) ≠ 0

def tangent (p y : Y) : H 2 := mapD a b F p (F p) y 1

abbrev chooseFrame (p : Y) := (L.data.cover (F p)).choose

def conormal (p y : Y) : H 2 →L[ℂ] ℂ :=
  normalForm L a s (F p) (chooseFrame F L p) (F y)

def window (p : Y) : Set Y := {y | y ∈ (b.coord p).source ∧
  F y ∈ (a.coord (F p)).source ∧ F y ∈ L.data.U (chooseFrame F L p)}


variable {a b F L s} (c : RegularZero (B:=B) a F L s) {p y : Y}

variable (a b F L) in
theorem window_mem (p : Y) : p ∈ window a b F L p :=
  ⟨b.mem p,a.mem _,(L.data.cover _).choose_spec⟩

include c in
theorem window_open (b : B.Pure 1) (p : Y) : IsOpen (window a b F L p) :=
  (b.coord p).open_source.inter (((a.coord (F p)).open_source.inter
    (L.data.U _).isOpen).preimage c.immersion.regular.continuous)

include c in
theorem tangent_ne (hy : y ∈ window a b F L p) : tangent a b F p y ≠ 0 := by
  intro he
  have hi := mapD_injective a b F c.immersion hy.1 hy.2.1
  exact one_ne_zero (hi (he.trans (map_zero _).symm))

include c in
theorem tangent_good (hy : y ∈ window a b F L p) : B.Good (tangent a b F p) y :=
  (mapD_good a b F c.immersion.regular hy.1 hy.2.1).clm_apply (good_const 1)

include c in
theorem conormal_good (hy : y ∈ window a b F L p) : B.Good (conormal a F L s p) y :=
  (grad_good a (component_good L s (c.good _) hy.2.2) hy.2.1).comp (c.immersion y).1

include c in
theorem annihilates (hy : y ∈ window a b F L p) (z : H 1) :
    conormal a F L s p y (mapD a b F p (F p) y z) = 0 := by
  have e : component L s (chooseFrame F L p) ∘ F =ᶠ[𝓝 y] 0 :=
    Eventually.of_forall fun w => by rw [comp_apply,component,c.zero,map_zero];rfl
  have h := composition a b F c.immersion.regular hy.1 hy.2.1
    (component_good L s (c.good _) hy.2.2)
  rw [grad_zero b e hy.1] at h
  exact DFunLike.congr_fun h.symm z

include c in
theorem conormal_ne (hy : y ∈ window a b F L p) : conormal a F L s p y ≠ 0 := by
  intro hz
  apply c.simple y
  apply ContinuousLinearMap.ext
  intro v
  rw [normal_change a s (c.good _) (c.zero _) (L.data.cover _).choose_spec hy.2.2
    (a.mem _) hy.2.1]
  change _ * conormal a F L s p y _ = 0
  rw [hz]
  exact mul_zero _

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Adjunction