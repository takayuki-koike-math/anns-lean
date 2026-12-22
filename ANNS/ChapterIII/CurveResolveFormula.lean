module

public import ANNS.ChapterIII.CurveResolveSupport
public import ANNS.ChapterIII.CompactSingularLocus
public import ANNS.ChapterIII.OpenModelPoint

/-! # ANNS III.2.71–72. No blow-up or resolution input for the original ideal in dimension one. -/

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

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}


set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
open Dimension
open scoped ENat
namespace Curve

variable (h : IsComplexManifold R) (b : PureDim R 1)

open Crossings
attribute [local instance] OpenLift.incl_open

include h b in
theorem formula (hi : I.IsCoherent) (hn : NonzeroOnComponents I) :
    ∃! D : Cartier.Divisor R, DefinesIdeal I D ∧ HasSNC (toWeil h D) := by
  have e := (resolve h b hi hn).formula_168
  rw [extend_id] at e
  exact e

include h b in
theorem monomial (hi : I.IsCoherent) (hn : NonzeroOnComponents I) (hx : x ∈ I.support) :
    Monomial I x :=
  monomial_at (invertible h b hi hn) (resolve h b hi hn).principal.normal.1 hx

include h b in
theorem local_construction (hi : I.IsCoherent) (hn : NonzeroOnComponents I)
    (U : Opens R.space) : LocalConstruction I U := by
  have hg := example_2_3_open h U
  have hb : PureDim (R.restrict U) 1 := fun _ => (ModeledAt.open_iff (inclusion R U)).mp (b _)
  have hp := (resolve hg hb (restrict_coherent h hi U) (restrict_nonzero h hi hn U)).principal
  exact ⟨_,𝟙 _,0,hg,Steps.identity (example_2_31_i hg) (Components.manifold_reduced hg) _,
    hp.invertible,hp.normal⟩

include h b in
theorem theorem_2_71 (hi : I.IsCoherent) (hn : NonzeroOnComponents I) (C : Set R.space) :
    ∃ U : Opens R.space, C ⊆ U ∧ U = ⊤ ∧ LocalConstruction I U ∧
      ∃ (T : LocRingSpC) (π : T ⟶ R.restrict U)
      (a : LogResolution (restrict I U) π), ∃! D : Cartier.Divisor T,
        DefinesIdeal (extendIdeal π (restrict I U)) D ∧ HasSNC (toWeil a.smooth D) := by
  have hl := local_construction h b hi hn ⊤
  obtain ⟨T,π,a⟩ := hl.resolve h hi hn
  exact ⟨⊤,fun _ _ => trivial,rfl,hl,T,π,a,a.formula_168⟩

end Curve

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
