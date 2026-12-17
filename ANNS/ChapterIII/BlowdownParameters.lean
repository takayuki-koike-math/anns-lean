module

public import ANNS.ChapterIII.BlowdownOffCenter
public import ANNS.ChapterIII.SliceCoordinates

/-! # ANNS III.2.15 (144). Inserting a line and a multiple of its normalized generator. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas HolBundle Bundle
open scoped LinearAlgebra.Projectivization Bundle

namespace Tautological

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] {p : ℙ ℂ E}

variable (b : E ≃L[ℂ] H (n+1))

variable (e : Frame E n)

def param (u : H n) (t : ℂ) : Total b := ⟨point e u,t • generator e (point e u)⟩

theorem param_line (u : H n) (t : ℂ) : line b (param b e u t) = point e u := rfl

theorem param_beta (u : H n) (t : ℂ) :
    beta b (param b e u t) = t • vector e u :=
  congrArg (t • ·) (generator_eq e u)

theorem param_lead (u : H n) (t : ℂ) :
    lead e (beta b (param b e u t)) = t := by
  rw [param_beta,map_smul,lead_vector,smul_eq_mul,mul_one]

theorem param_rest (u : H n) (t : ℂ) :
    rest e (beta b (param b e u t)) = t • u := by
  rw [param_beta,map_smul,rest_vector]

theorem formula_144 (i : Fin (n+1)) (u : H n) (t : ℂ) :
    let v := b (beta b (param b (frame b i) u t))
    v i = t ∧ ∀ j : Fin n, v (i.succAbove j) = t * u j :=
  ⟨param_lead b (frame b i) u t,fun j ↦ congrFun (param_rest b (frame b i) u t) j⟩

theorem param_regular {A : Atlas X} {x : X} {u : X → H n} {t : X → ℂ}
    (hu : A.Good u x) (ht : A.Good t x) :
    A.RegularAt (structureAtlas b) (fun z ↦ param b e (u z) (t z)) x := by
  have hv := hu.postcomp (vector_analytic e _)
  refine (regular_iff b).mpr ⟨mk_regular b hv (vector_ne e _) ?_,?_⟩
  · exact Eventually.of_forall fun z ↦ mem_line (vector e (u z)) _
  · exact (ht.smul hv).congr (Eventually.of_forall fun z ↦ (param_beta b e (u z) (t z)).symm)

theorem recover {z : Total b} (hz : line b z ∈ window e) :
    param b e (ratios e (line b z)) (lead e (beta b z)) = z := by
  apply ext b
  · exact point_ratios e hz
  · rw [param_beta,← generator_eq]
    change lead e _ • normalized (lead e) (point e _) = _
    rw [point_ratios e hz]
    exact (factor b (e := e) hz).symm

end Tautological

end ANNS.ChapterIII.ComplexGeometry
