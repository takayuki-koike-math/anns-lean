module

public import ANNS.ChapterIII.LineAtlasFrames

/-! # ANNS III.2.130. Extract the constant circle cocycle from unitary frames, retaining its nilpotent data -/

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

theorem cm_injective (R : LocRingSpC) {ι : Type} (O : ι → Opens R.space) (n : ℕ) :
    Function.Injective (cm O (inclusion R) n) := by
  intro x y he
  funext t
  apply phase_ext
  intro p
  rw [← valAt_inclusion,← valAt_inclusion]
  exact congrArg (fun z ↦ valAt R z p) (congrFun he t)

theorem transition_phase (u : Flat.Structure R M 1) (t : Fin 2 → u.frames.I) :
    ∃ f : Phase R (meet u.frames.U t),
      (inclusion R).hom.app (op (meet u.frames.U t)) f = u.frames.line.a t := by
  obtain ⟨i,j,rfl⟩ : ∃ i j, t = ![i,j] :=
    ⟨t 0,t 1,by funext l; fin_cases l <;> rfl⟩
  let Z := meet u.frames.U ![i,j]
  have hi : Z ≤ u.frames.U i := fun _ hx ↦ hx 0
  have hj : Z ≤ u.frames.U j := fun _ hx ↦ hx 1
  obtain ⟨f,hf⟩ := (unitary_scalar _).mp
    (Flat.restrict (u.compatible i j) (le_inf hi hj))
  refine ⟨f,?_⟩
  have he : edge (hol R).obj u.frames.U u.frames.line.a i j hi hj =
      u.frames.line.a ![i,j] := res_id _ _
  apply Additive.toMul.injective
  apply Units.ext
  exact hf.symm.trans ((frames_transition u.frames i j hi hj).symm.trans
    (congrArg (fun z ↦ (toUnit R z).val) he))

theorem lift_frames (u : Flat.Structure R M 1) :
    ∃ f : Comparison.A (loc R) u.frames.U 1, d (loc R) u.frames.U 1 f = 0 ∧
      cm u.frames.U (inclusion R) 1 f = u.frames.line.a := by
  choose f h using transition_phase u
  have he : cm u.frames.U (inclusion R) 1 f = u.frames.line.a := funext h
  refine ⟨f,cm_injective R _ _ ?_,he⟩
  rw [map_zero,← d_cm,he]
  exact u.frames.line.closed

end FlatLines

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
