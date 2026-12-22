module

public import ANNS.ChapterIII.ScalarLocallyConstant
public import ANNS.ChapterII.RingedPic
public import ANNS.ChapterII.CechGlobalCoefficients
public import ANNS.ChapterII.TopologicalComparisonCochains

/-! # ANNS III.2.130. The inclusion of locally constant circle coefficients in holomorphic units -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

namespace FlatLines
open Plurisubharmonic.Poles
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option maxRecDepth 5800

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open scoped Classical
set_option synthInstance.maxHeartbeats 260000

abbrev loc (R : LocRingSpC) := GX R.space.toTopCat (Additive Circle)
abbrev hol (R : LocRingSpC) := Descent.units R.space.toRingedSpace
abbrev Phase (R : LocRingSpC) (U : Opens R.space) := (loc R).obj.obj (op U)
abbrev UnitSec (R : LocRingSpC) (U : Opens R.space) := (hol R).obj.obj (op U)
abbrev toUnit (R : LocRingSpC) {U : Opens R.space} (s : UnitSec R U) : (Sections R.space U)ˣ :=
  (Descent.unitSection R.space.toRingedSpace U s).toMul
abbrev phase (R : LocRingSpC) {U : Opens R.space} (s : Phase R U) (x : U) : ℂ := (s.val x).toMul.val

theorem phase_const (s : Phase R U) : IsLocallyConstant (phase R s) :=
  IsLocallyConstant.comp s.property (fun t : Additive Circle ↦ t.toMul.val)

theorem phase_norm (s : Phase R U) (x : U) : ‖phase R s x‖ = 1 := Circle.norm_coe _

theorem phase_ext {s t : Phase R U} (he : ∀ x : U, phase R s x = phase R t x) : s = t := by
  apply Subtype.ext
  funext x
  exact Additive.toMul.injective (Subtype.ext (he x))

def scalar (R : LocRingSpC) {U : Opens R.space} (s : Phase R U) : Sections R.space U :=
  (scalar_section (R := R) (phase_const s)).choose

theorem scalar_germ (s : Phase R U) : ScalarGerms R (scalar R s) (phase R s) :=
  (scalar_section (R := R) (phase_const s)).choose_spec

theorem scalar_zero (R : LocRingSpC) (U : Opens R.space) : scalar R (0 : Phase R U) = 1 := by
  apply scalar_ext (scalar_germ _)
  intro p
  change _ = germAt R _ (R.scalar 1)
  rw [map_one,map_one,map_one]

theorem scalar_add (s t : Phase R U) : scalar R (s+t) = scalar R s * scalar R t := by
  apply scalar_ext (scalar_germ _)
  intro p
  rw [map_mul,scalar_germ s p,scalar_germ t p]
  change _ = germAt R _ (R.scalar (phase R s p * phase R t p))
  rw [map_mul,map_mul]

def embed (R : LocRingSpC) (U : Opens R.space) : Phase R U →+ UnitSec R U where
  toFun s := Additive.ofMul (⟨scalar R s,scalar R (-s),
    by rw [← scalar_add,add_neg_cancel,scalar_zero],
    by rw [← scalar_add,neg_add_cancel,scalar_zero]⟩ : (Sections R.space U)ˣ)
  map_zero' := Additive.toMul.injective (Units.ext (scalar_zero R U))
  map_add' s t := Additive.toMul.injective (Units.ext (scalar_add s t))

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
