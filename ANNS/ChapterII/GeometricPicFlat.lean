module

public import ANNS.ChapterII.GeometricPicTopological
public import ANNS.ChapterII.FramePullbackPower

/-! # ANNS II.3.104. Flat presentations of invertible sheaves, integral Chern classes and actual tensor powers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

namespace ANNS.ChapterII.Ringed.GeometricPic

open Descent Modules
open InternalHom (space)
open GeometricDescent (atPoint smoothRing)
open OrderedCech OrderedCech.Comparison
open Transition (UnitGroup)
open scoped Manifold ContDiff Classical
attribute [local instance] has_ext
variable {S : TopCat.{0}} {B : Functions S} {U V : Opens S} {P : AddLocal S UnitGroup}

open ANNS.AlgebraicTopology CousinData ContinuousAtlas
open Transition OrderedCech.TopologicalComparison
open InternalHom (scalars)
open FramePullback (power)
open scoped ContinuousAtlas

namespace Continuous
variable {M : Modules.Mod (CT S)}

def AdmitsFlat (M : Modules.Mod (CT S)) : Prop :=
  ∃ F : CousinData.Flat.Presented S ℂˣ ℂ,
    Nonempty (M ≅ (atlas F.space).moduleSheaf)

theorem admits_iff (h : Modules.Invertible M) (b : Framing M) :
    AdmitsFlat M ↔ ∃ F : CousinData.Flat.Presented S ℂˣ ℂ,
      (fromFrames b).atlas.Isomorphic F.space.atlas := by
  apply exists_congr
  intro F
  rw [← class_eq_iff h (atlas F.space).invertible,
    ← (continuousLines S).injective.eq_iff,continuousLines_apply h b]
  change bundleClass (fromFrames b) = continuousLines S (ofData (atlas F.space)) ↔ _
  rw [continuousLines_atlas]
  exact Quotient.eq

variable [T2Space S] [ParacompactSpace S]

theorem flat_iff_complex (h : Modules.Invertible M) :
    AdmitsFlat M ↔ Sheaf.H.map (coefficient S (fromInteger ℂ 1)) 2
      (chern S (lineClass M h)) = 0 := by
  let b := framing ⟨M,h⟩
  rw [admits_iff h b,chern_lines,continuousLines_apply h b]
  exact flat_presentation_iff (fromFrames b)

def singular (hS : LocallyContractibleSpace S) : Pic (CT S) ≃+ LineClass.IntegralH2 S :=
  (continuousLines S).trans (example_3_86_lc hS)

theorem singular_apply (hS : LocallyContractibleSpace S) (c : Presentation S ℂˣ ℂ) :
    singular hS (ofData (atlas c)) = singularChern c.atlas.cocycle := by
  rw [singular,AddEquiv.trans_apply,continuousLines_atlas,example_3_86_lc_apply]

theorem flat_iff_periods (hS : LocallyContractibleSpace S) (h : Modules.Invertible M) :
    AdmitsFlat M ↔ evalSingular S ℤ 2 (singular hS (lineClass M h)) = 0 := by
  let b := framing ⟨M,h⟩
  rw [admits_iff h b,singular,AddEquiv.trans_apply,continuousLines_apply h b,
    example_3_86_lc_apply,admits_flat_iff_periods hS]

variable [Module.Finite ℤ (IntegralSingularHomology S 1)]
variable (hS : LocallyContractibleSpace S)
include hS

theorem flat_iff_torsion (h : Modules.Invertible M) :
    AdmitsFlat M ↔ lineClass M h ∈ Submodule.torsion ℤ (Pic (CT S)) := by
  let b := framing ⟨M,h⟩
  rw [admits_iff h b,← FramePullback.torsion_map (continuousLines S),continuousLines_apply h b,
    flat_iff_line_torsion hS]

theorem flat_iff_power (h : Modules.Invertible M) :
    AdmitsFlat M ↔ ∃ n : ℕ, 0 < n ∧ Nonempty (power M n ≅ scalars (CT S)) :=
  (flat_iff_torsion hS h).trans (FramePullback.torsion_iff h)
end Continuous

end ANNS.ChapterII.Ringed.GeometricPic
