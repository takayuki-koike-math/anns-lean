module

public import ANNS.ChapterII.LocalDRFrame

/-! # ANNS II.3.65, II.3.73. Local spanning in rank one and the constant scalar sheaf. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.LocalDeRham

open FunctionRegularity SheafModules
open scoped ContDiff Manifold
variable {X : TopCat.{0}} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] {U V W : Opens X} {P Q : LinearOpenPresheaf.{0,0} X}
variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X]

namespace Diagram

variable (D : Diagram E X)

def RankOne : Prop := ∀ U : Opens X, ContractibleSpace U → Module.finrank ℂ (D.Closed U) = 1

namespace Frame
variable {D} (s : D.Frame)

theorem map_injective (U : Opens X) : Function.Injective (s.map.val.app (op U)) := by
  apply (injective_iff_map_eq_zero (s.map.val.app (op U)).hom).mpr
  intro f hf
  let g : (localValues X ⊤).ring U := f
  have hz : (D.w 0).locScale U g (s.sec U).val = 0 :=
    (s.map_value U g).symm.trans ((congrArg (D.value (U := U)) hf).trans
      (map_zero (D.ι.val.app (op U)).hom))
  change g = (0 : (localValues X ⊤).ring U)
  apply Subtype.ext
  funext x
  obtain ⟨V,hx,i,h⟩ := local_scalar g x
  have he := (D.w 0).locScale_res i g _ h (s.sec U).val
  rw [hz,map_zero,s.res] at he
  exact (smul_eq_zero.mp he.symm).resolve_right (s.nonzero V ⟨x.val,hx⟩)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [T2Space X] [SigmaCompactSpace X] in
theorem spans (r : D.RankOne) (V : Opens X) [ContractibleSpace V] (t : D.Closed V) :
    ∃ z : ℂ, z • (s.sec V).val = t.val := by
  have hn : s.sec V ≠ 0 := fun h ↦ s.nonzero V (Set.nonempty_coe_sort.mp inferInstance)
    (congrArg Subtype.val h)
  have hm : t ∈ Submodule.span ℂ {s.sec V} := by
    rw [(finrank_eq_one_iff_of_ne_zero _ hn).mp (r V inferInstance)]
    exact Submodule.mem_top
  obtain ⟨z,hz⟩ := Submodule.mem_span_singleton.mp hm
  exact ⟨z,congrArg Subtype.val hz⟩

theorem map_epi (r : D.RankOne) : Epi s.map := by
  apply (epi_iff_local_lifting _ _).mpr
  intro U t x hx
  obtain ⟨V,hxV,i,hV⟩ := shrink E U x hx
  let b : Sec (Coeff X) D.H0 V := D.H0.val.map (homOfLE i).op t
  obtain ⟨z,hz⟩ := s.spans r V (D.sectionsEquiv V b)
  let g : (localValues X ⊤).ring V := (localValues X ⊤).restrict (homOfLE (le_top : V ≤ ⊤))
    ((localValues X ⊤).sectionOf (fun _ ↦ z)
      (fun _ ↦ ⟨trivial,Filter.Eventually.of_forall fun _ ↦ rfl⟩))
  exact ⟨V,i,⟨g,D.value_injective V ((s.map_const V g z (fun _ ↦ rfl)).trans hz)⟩,hxV⟩

def iso (r : D.RankOne) : Regular (Coeff X) ≅ D.H0 := by
  let : Mono s.map := (mono_iff_sections_injective _ _).mpr s.map_injective
  let : Epi s.map := s.map_epi r
  letI := isIso_of_mono_of_epi s.map
  exact asIso s.map

end Frame
end Diagram

end ANNS.ChapterII.LocalDeRham
