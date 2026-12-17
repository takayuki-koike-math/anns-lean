module

public import ANNS.ChapterIII.HorizontalBundle
public import ANNS.ChapterIII.ComplexCharts

/-! # ANNS III.2.10(i). Omit a coordinate transversal to the complex tangent space -/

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

namespace LeviLeaf

open Function Complex Hypersurface OneOne Defining

variable {L E : Type} [TopologicalSpace L] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : Atlas X} {ι : L → X} {u : E} {p q : L}

variable {ρ : H (m+1) → ℝ} {x : H (m+1)} {M : Set (H (m+1))}
    {j : Fin (m+1)}

def omitCoord (j : Fin (m+1)) : H (m+1) →L[ℂ] H m :=
  ContinuousLinearMap.pi fun k ↦ ContinuousLinearMap.proj (j.succAbove k)

theorem omit_apply (j : Fin (m+1)) (v : H (m+1)) (k : Fin m) :
    omitCoord j v k = v (j.succAbove k) := rfl

theorem transverse (hr : Defines M 2 ρ x) : ∃ j, del ρ x (e j) ≠ 0 := by
  by_contra! h
  have hs : ContDiffAt ℝ 2 ρ x := hr.regularity.self_of_nhds
  apply partial_ne_zero (hs.differentiableAt (by simp)) hr.regular
  apply (Pi.basisFun ℂ (Fin (m+1))).ext
  intro i
  rw [Pi.basisFun_apply,LinearMap.zero_apply]
  exact h i

theorem omitted_line {v : H (m+1)} (h : omitCoord j v = 0) : v = v j • e j := by
  funext i
  by_cases hi : i = j
  · simp [hi,e]
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hi
  have hv : v (j.succAbove k) = 0 := congrFun h k
  simp [hv,e,hi]

theorem omit_iso (hr : Defines M 2 ρ x) (hj : del ρ x (e j) ≠ 0) :
    Bijective (fun v : tangent ρ x ↦ omitCoord j v.val) := by
  let P := (omitCoord j).toLinearMap.comp (tangent ρ x).subtype
  have hi : Injective P := by
    apply (injective_iff_map_eq_zero P).mpr
    intro v hv
    have he : v.val = v.val j • e j := omitted_line hv
    have h₀ : del ρ x v.val = 0 := v.property
    rw [he,map_smul,smul_eq_mul] at h₀
    apply Subtype.ext
    exact he.trans (by rw [(mul_eq_zero.mp h₀).resolve_right hj,zero_smul]; rfl)
  have hs : ContDiffAt ℝ 2 ρ x := hr.regularity.self_of_nhds
  have hd : Module.finrank ℂ (tangent ρ x) = Module.finrank ℂ (H m) := by
    simp only [H,Module.finrank_pi,Fintype.card_fin]
    exact Nat.add_right_cancel (tangent_dim (hs.differentiableAt (by simp)) hr.regular)
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P) hd).mp hi⟩

end LeviLeaf


end ANNS.ChapterIII.ComplexGeometry
