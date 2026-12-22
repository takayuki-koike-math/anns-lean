module

public import ANNS.ChapterIII.ToroidalCycles

/-! # ANNS III.2.202. The class of a multiplicative atlas in the original group of line bundles -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open ComplexGeometry ComplexTangent ComplexGeometry.AnalyticGeometry HolBundle
open Picard (Classes Z O c1 picIso c1_iff toPic)
attribute [local instance] OrderedCech.has_ext


namespace Multipliers
variable {X : Type} [TopologicalSpace X] {B : Atlas X} {I J : Type} {U : I → Opens X}
  {V : J → Opens X} {W D : Opens X} {z : X}
open FiberExpansion


namespace Cycle
variable (C : Cycle B U) (hu : iSup U = ⊤)

abbrev cech : Global B.units 1 := OrderedCech.leg B.units.obj 1 hu (cl C.form C.closed)

def bundle : BundleClasses B 1 := (HolBundle.Line.cechIso B).symm (C.cech hu)

theorem cech_bundle : HolBundle.Line.cechIso B (C.bundle hu) = C.cech hu :=
  AddEquiv.apply_symm_apply _ _

theorem class_congr {a b : Co B U 1} {h : d B.units U 1 a = 0} {k : d B.units U 1 b = 0}
    (e : a = b) : cl a h = cl b k := by subst b; rfl

theorem represent (L : BundleClasses B 1) :
    ∃ (I : Type) (U : I → Opens X) (hu : iSup U = ⊤) (C : Cycle B U),C.bundle hu = L := by
  obtain ⟨D,z,hz⟩ := global_rep B.units 1 (HolBundle.Line.cechIso B L)
  obtain ⟨b,hb,rfl⟩ := cl_surj z
  refine ⟨_,D.family,D.total,ofCo b hb,?_⟩
  apply (HolBundle.Line.cechIso B).injective
  rw [cech_bundle,cech,← hz]
  exact congrArg _ (class_congr (ofCo_form b hb))

theorem eq_iff (D : Cycle B U) : C.bundle hu = D.bundle hu ↔
    ∃ v : Co B U 0,d B.units U 0 v = C.form - D.form := by
  rw [← (HolBundle.Line.cechIso B).injective.eq_iff,cech_bundle,cech_bundle,cech,cech,
    (exercise_II_3_ii _ hu).eq_iff,cl_change C.closed D.closed]

def restrict (r : Refinement (X:=TopCat.of X) U V) : Cycle B V where
  t i j := C.t (r.index i) (r.index j)
  unit i j := {
    hol := fun x hx => (C.unit _ _).hol x ⟨r.le i hx.1,r.le j hx.2⟩
    nz := fun x hx => (C.unit _ _).nz x ⟨r.le i hx.1,r.le j hx.2⟩ }
  triple i j k z hi hj hk := C.triple _ _ _ z (r.le i hi) (r.le j hj) (r.le k hk)

theorem restrict_form (r : Refinement (X:=TopCat.of X) U V) :
    (C.restrict r).form = OrderedCech.pull B.units.obj r 1 C.form := by
  apply CechOne.ext
  intro i j
  rw [edge_pull B.units.obj r]
  apply at_ext (B:=B) (W:=V i ⊓ V j)
  intro x
  rw [read,read]
  rfl

theorem restrict_bundle (r : Refinement (X:=TopCat.of X) U V) (hv : iSup V = ⊤) :
    (C.restrict r).bundle hv = C.bundle hu := by
  apply (HolBundle.Line.cechIso B).injective
  rw [cech_bundle,cech_bundle,cech,cech,← leg_apply B.units 1 hu hv r,cl_pull]
  exact congrArg _ (class_congr (C.restrict_form r))

end Cycle

end Multipliers

end ANNS.ChapterIII.Kazama.Toroidal
