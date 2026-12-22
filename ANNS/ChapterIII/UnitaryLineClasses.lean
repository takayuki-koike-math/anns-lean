module

public import ANNS.ChapterIII.PicardUnitaryRange
public import ANNS.ChapterIII.UnitaryGluing
public import ANNS.ChapterIII.LinePicard

/-! # ANNS III.2.130. Compatible holomorphic line bundles and the unique class in sheaf cohomology -/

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

variable {ι : Type} {O : ι → Opens R.space} {c : Comparison.A (loc R) O 1}
    {b : Comparison.A (hol R) O 0}

open SpaceBundle RankDescent
variable {M N : Modules.Mod R.space.toRingedSpace}

theorem sheaf_image_iff (hM : Modules.Invertible M) :
    Descent.lineClass M hM ∈ Set.range (sheafI R) ↔ Flat.definition_2_123 R M 1 := by
  rw [← image_iff_flat hM]
  let e := comparison (R := R) (loc R)
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨e.symm x,hx⟩
  · rintro ⟨x,hx⟩
    refine ⟨e x,?_⟩
    change I R (e.symm (e x)) = _
    rw [AddEquiv.symm_apply_apply,hx]

theorem sheaf_unique [CompactSpace R.space] (a : IsComplexSpace R) (hM : Modules.Invertible M) :
    Flat.definition_2_123 R M 1 ↔ ∃! x, sheafI R x = Descent.lineClass M hM := by
  rw [← sheaf_image_iff hM]
  exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,hx,fun y hy ↦ sheaf_injective a (hy.trans hx.symm)⟩,fun h ↦ h.exists⟩

open HolBundle

variable {X : Type} [TopologicalSpace X] {A : Atlas X} (L : Object A 1)

def HasFlatStructure : Prop := Flat.definition_2_123 A.object L.sheaf 1

theorem presentation_iff [T2Space X] [SecondCountableTopology X] :
    HasFlatStructure L ↔ ∃ E : Object A 1,
      Nonempty (L.sheaf ≅ E.sheaf) ∧ E.data.IsUnitaryFlat := by
  rw [HasFlatStructure,Presentation.flat_bundle_iff]
  exact and_iff_right one_pos

theorem holomorphic_line_iff [T2Space X] [SecondCountableTopology X] [CompactSpace X] :
    HasFlatStructure L ↔
      ∃! x, sheafI A.object x = Line.picardIso A (bundleClass L) :=
  let _ : CompactSpace A.object.space := (inferInstance : CompactSpace X)
  sheaf_unique (example_2_31_i A.manifold) L.rank

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
