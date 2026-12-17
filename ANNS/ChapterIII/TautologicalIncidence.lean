module

public import ANNS.ChapterIII.TautologicalTotal

/-! # ANNS III.2.14–15. The topology of the incidence subspace and its closedness. -/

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

def incidence (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] : Set (ℙ ℂ E × E) :=
  {z | z.2 ∈ z.1.submodule}

theorem continuousAt_iff {f : X → Total b} {x : X} :
    ContinuousAt f x ↔ ContinuousAt (line b ∘ f) x ∧ ContinuousAt (beta b ∘ f) x := by
  constructor
  · exact fun h ↦ ⟨((projection b _).1.comp h),((continuous_beta b).continuousAt.comp h)⟩
  · rintro ⟨hp,hv⟩
    obtain ⟨e,he⟩ := (coordinates b).cover (f x).proj
    refine ((bundle b).data.e e).continuousAt_of_comp_left hp he ?_
    exact hp.prodMk_nhds (continuousAt_pi.mpr fun _ ↦ (lead e).continuous.continuousAt.comp hv)

def incidenceHomeo : Total b ≃ₜ incidence E where
  toFun z := ⟨(line b z,beta b z),incident b z⟩
  invFun z := insert b z.val.1 z.val.2 z.property
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := ((projection b).continuous.prodMk (continuous_beta b)).subtype_mk _
  continuous_invFun := continuous_iff_continuousAt.mpr fun _ ↦
    (continuousAt_iff b).mpr
      ⟨continuous_subtypeVal.fst.continuousAt,continuous_subtypeVal.snd.continuousAt⟩

theorem incidence_closed (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsClosed (incidence E) := by
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro z hz
  have h : z.2 ≠ 0 := fun he ↦ hz (show z.2 ∈ z.1.submodule from
    he.symm ▸ z.1.submodule.zero_mem)
  have hn : Projectivization.mk ℂ z.2 h ≠ z.1 :=
    fun he ↦ hz (show z.2 ∈ z.1.submodule by rw [← he]; exact mem_line _ _)
  let S := {q : ℙ ℂ E × E // q.2 ≠ 0}
  let y : S := ⟨z,h⟩
  have ho : IsOpen {q : ℙ ℂ E × E | q.2 ≠ 0} := isOpen_ne.preimage continuous_snd
  have hs : IsOpen {q : S | Projectivization.mk ℂ q.val.2 q.property ≠ q.val.1} :=
    isOpen_ne_fun (Projectivization.continuous_mk continuous_subtypeVal.snd _)
      continuous_subtypeVal.fst
  refine mem_of_superset ((ho.isOpenMap_subtypeVal _ hs).mem_nhds (x := z) ⟨y,hn,rfl⟩) ?_
  rintro _ ⟨q,hq,rfl⟩ hmem
  exact hq (line_eq q.property hmem)

end Tautological

end ANNS.ChapterIII.ComplexGeometry
