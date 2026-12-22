module

public import ANNS.ChapterIII.HolomorphicExpSequence

/-! # ANNS III.2.137. Point values and comparison with the continuous exponential sequence -/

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

namespace Picard
open ANNS.LineClass (Exp period period_ne)
open Function
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 4600
set_option maxHeartbeats 1800000

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] has_ext
open Potentials.FlatLines (hol UnitSec toUnit ScalarGerms scalar_section scalar_ext)
set_option synthInstance.maxHeartbeats 260000

open ExponentialSequence (continuousValues)
open Transition (UnitGroup)

def evaluate (h : IsComplexSpace R) (U : Opens R.space) :
    Sections R.space U →+ (continuousValues R.space.toTopCat ℂ).group U where
  toFun s := ⟨fun p => R.value p s,ReducedFunctions.continuous_value h s⟩
  map_zero' := Subtype.ext (funext fun p => map_zero (R.value p))
  map_add' s t := Subtype.ext (funext fun p => map_add (R.value p) s t)

def evaluateUnits (h : IsComplexSpace R) (U : Opens R.space) :
    UnitSec R U →+ (continuousValues R.space.toTopCat UnitGroup).group U where
  toFun s := ⟨fun p => Additive.ofMul (Units.map (R.value p).toMonoidHom (toUnit R s)),by
    apply Units.continuous_iff.mpr
    exact ⟨ReducedFunctions.continuous_value h (toUnit R s).val,
      ReducedFunctions.continuous_value h (toUnit R s).inv⟩⟩
  map_zero' := Subtype.ext (funext fun p => Additive.toMul.injective
    (Units.ext (map_one (R.value p))))
  map_add' s t := Subtype.ext (funext fun p => Additive.toMul.injective
    (Units.ext (map_mul (R.value p) (toUnit R s).val (toUnit R t).val)))

def values (h : IsComplexSpace R) : O R ⟶ ExponentialSequence.scalars R.space.toTopCat where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (evaluate h U.unop)
    naturality := by
      intro U V i
      ext a
      exact Subtype.ext (funext fun p => R.value_res i.unop.le a p) }

def unitValues (h : IsComplexSpace R) : hol R ⟶ ExponentialSequence.units R.space.toTopCat where
  hom := {
    app := fun U => AddCommGrpCat.ofHom (evaluateUnits h U.unop)
    naturality := by
      intro U V i
      ext a
      exact Subtype.ext (funext fun p => Additive.toMul.injective
        (Units.ext (R.value_res i.unop.le (toUnit R a).val p))) }

def valueDiagram (h : IsComplexSpace R) :
    sequence h ⟶ ExponentialSequence.sequence R.space.toTopCat :=
  ShortComplex.homMk (𝟙 _) (values h) (unitValues h) (by
    ext U a
    exact Subtype.ext (funext fun p => (constants_value R (Int.castAddHom ℂ) a p).symm)) (by
    ext U a
    exact Subtype.ext (funext fun p => Additive.toMul.injective
      (Units.ext (exp_value h a p).symm)))

theorem same_boundary (h : IsComplexSpace R) (q : ℕ) (y : Hs (hol R) q) :
    connectingS (ExponentialSequence.sequence_exact R.space.toTopCat) q
        (Sheaf.H.map (unitValues h) q y) = connectingS (formula_192 h) q y := by
  have a := Sheaf.H.δ_naturality q (q+1) rfl (formula_192 h)
    (ExponentialSequence.sequence_exact R.space.toTopCat) (valueDiagram h) y
  exact a.trans (Comparison.map_id _)

end Picard

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
