module

public import Oka.SaturationGerms
public import Oka.SharpMultiplier

/-! Changing from a family to the global submodule it spans does not alter the germ span. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Saturation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule JetInterpolation
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E F Z : Set Y} {p y : Y} {U V W : Opens Y}
variable (P Q : Submodule (Coeff S ⊤) (Sec M ⊤)) (K L : M.Submodule)
variable {T : Type} (v : T → Sec M ⊤) (s : Sec M ⊤)

theorem scalar (p : Y) (r : Coeff S ⊤) :
    let _ := structureAt c M p
    atPoint c M p (r • s) = global S p r • atPoint c M p s :=
  (act_germ c M trivial r s).symm

theorem span_range (p : Y) :
    localSpan c (Submodule.span (Coeff S ⊤) (range v)) p = Uniformity.spanOf c v p := by
  let _ := structureAt c M p
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨⟨z,hz⟩,rfl⟩
    change atPoint c M p z ∈ Uniformity.spanOf c v p
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨t,rfl⟩ := h
      exact Uniformity.family_mem c v trivial t
    | zero => rw [atPoint,ComplexStalk.at_zero]; exact Submodule.zero_mem _
    | add x y _ _ i j =>
      rw [atPoint,ComplexStalk.at_add]
      exact Submodule.add_mem _ i j
    | smul a x _ i =>
      rw [scalar]
      exact Submodule.smul_mem _ _ i
  apply Submodule.span_le.mpr
  rintro _ ⟨t,rfl⟩
  exact element c _ (Submodule.subset_span (mem_range_self t)) p

variable [Fintype T]

theorem tuple_image : (∃ t, action (Presentation.project v) ⊤ t = s) ↔
    s ∈ Submodule.span (Coeff S ⊤) (range v) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  change (∃ t : Row S T ⊤, (∑ j, t j • rst M le_top (v j)) = s) ↔ _
  simp only [rst_id]

theorem local_expression (p : Y) (h : atPoint c M p s ∈ Uniformity.spanOf c v p) :
    ∃ (V : Opens Y), p ∈ V ∧ ∃ t, action (Presentation.project v) V t = rst M le_top s := by
  obtain ⟨V,i,hv,r,hr⟩ := (Uniformity.expression c v trivial _).mp h
  obtain ⟨W,hw,j,k,e⟩ := ComplexStalk.common hr
  rw [lin_cut] at e
  exact ⟨W,hw,cut j r,e⟩
end Oka.Grauert.Saturation
