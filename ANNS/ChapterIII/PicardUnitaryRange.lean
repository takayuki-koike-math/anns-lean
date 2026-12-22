module

public import ANNS.ChapterIII.UnitaryFrameCocycle
public import ANNS.ChapterIII.UnitaryPicardInjection

/-! # ANNS III.2.130. The image of the circle map consists exactly of unitary flat invertible modules -/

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

def atlasOfCircle (ho : iSup O = ⊤) (c : Comparison.A (loc R) O 1)
    (hc : d (loc R) O 1 c = 0) : Descent.Atlas R.space.toRingedSpace where
  I := ι
  U := O
  total := ho
  a := cm O (inclusion R) 1 c
  closed := by rw [d_cm,hc,map_zero]

def structureOfCircle (ho : iSup O = ⊤) (c : Comparison.A (loc R) O 1)
    (hc : d (loc R) O 1 c = 0) :
    Flat.Structure R (atlasOfCircle ho c hc).moduleSheaf 1 := by
  refine ⟨one_pos,frames R _,fun i j ↦ (unitary_scalar _).mpr ?_⟩
  refine ⟨edge (loc R).obj O c i j inf_le_left inf_le_right,
    (frames_value (R := R) (atlasOfCircle ho c hc) i j).trans ?_⟩
  exact congrArg (fun t ↦ (toUnit R t).val) (edge_inclusion c i j inf_le_left inf_le_right)

theorem class_circle (ho : iSup O = ⊤) (hc : d (loc R) O 1 c = 0) :
    I R (leg (loc R).obj 1 ho (cl c hc)) = Descent.ofData (atlasOfCircle ho c hc) := by
  apply (Descent.remark_3_104 _).injective
  rw [I_cech,Descent.ofData_cech,globalCoeff_leg,cl_cm]
  rfl

theorem flat_of_image (hM : Modules.Invertible M) {y : Global (loc R) 1}
    (hy : I R y = Descent.lineClass M hM) : Flat.definition_2_123 R M 1 := by
  obtain ⟨D,z,rfl⟩ := global_rep (loc R) 1 y
  obtain ⟨f,hf,rfl⟩ := cl_surj z
  rw [class_circle] at hy
  obtain ⟨e⟩ : Nonempty (M ≅ (atlasOfCircle D.total f hf).moduleSheaf) := Quotient.exact hy.symm
  exact transport_flat e (structureOfCircle D.total f hf)

theorem image_iff_flat (hM : Modules.Invertible M) :
    Descent.lineClass M hM ∈ Set.range (I R) ↔ Flat.definition_2_123 R M 1 := by
  constructor
  · rintro ⟨y,hy⟩
    exact flat_of_image hM hy
  rintro ⟨u⟩
  obtain ⟨f,hf,he⟩ := lift_frames u
  refine ⟨leg (loc R).obj 1 u.frames.cover (cl f hf),?_⟩
  apply (Descent.remark_3_104 _).injective
  rw [I_cech,globalCoeff_leg,cl_cm,Descent.remark_3_104_apply hM u.frames.line]
  exact congrArg (leg (hol R).obj 1 u.frames.cover) (cl_eq_mk _ _ _ _ he)

theorem unique_flat_class [CompactSpace R.space] (a : IsComplexSpace R) (hM : Modules.Invertible M) :
    Flat.definition_2_123 R M 1 ↔ ∃! x, I R x = Descent.lineClass M hM := by
  rw [← image_iff_flat hM]
  exact ⟨fun ⟨x,hx⟩ ↦ ⟨x,hx,fun y hy ↦ lemma_2_130 a (hy.trans hx.symm)⟩,fun h ↦ h.exists⟩

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
