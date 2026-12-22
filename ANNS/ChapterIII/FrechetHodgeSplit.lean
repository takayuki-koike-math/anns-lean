module

public import ANNS.ChapterIII.FrechetHarmonicIso
public import ANNS.ChapterIII.FrechetCoexact

/-! # ANNS III.2.120. The orthogonal decomposition in the smooth complex -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

set_option maxHeartbeats 1000000
namespace ANNS.ChapterIII.FrechetHodge
open Topology Filter Set Function NonnegativeCohomology DolbeaultQuotient
open scoped InnerProductSpace Classical
set_option maxRecDepth 4096

variable (C : ComplexData) (q : ℕ)

abbrev Exact := (prev C q).range
abbrev Coexact := (C.b q).range

def Perp (U V : Submodule ℂ (F C q)) : Prop :=
  ∀ u ∈ U,∀ v ∈ V,⟪j C q u,j C q v⟫_ℂ = 0

theorem perp_disjoint {U V : Submodule ℂ (F C q)} (h : Perp C q U V) : Disjoint U V := by
  apply Submodule.disjoint_def.mpr
  intro u hu hv
  exact (C.stage q).injective (((inner_self_eq_zero (𝕜 := ℂ)).mp (h u hu u hv)).trans
    (map_zero _).symm)

theorem harmonic_exact : Perp C q (Harmonic C q) (Exact C q) := by
  rintro u hu _ ⟨v,rfl⟩
  exact inner_eq_zero_symm.mp (harmonic_prev C q ⟨u,hu⟩ v)

theorem harmonic_coexact : Perp C q (Harmonic C q) (Coexact C q) := by
  rintro u hu _ ⟨v,rfl⟩
  rw [← C.adjoint,((is_harmonic C q u).mp hu).1,map_zero,inner_zero_left]

theorem exact_coexact : Perp C q (Exact C q) (Coexact C q) := by
  rintro _ ⟨u,rfl⟩ _ ⟨v,rfl⟩
  rw [← C.adjoint,d_prev,map_zero,inner_zero_left]

theorem harmonic_rest : Perp C q (Harmonic C q) (Exact C q ⊔ Coexact C q) := by
  intro u hu v hv
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hv
  rw [map_add,inner_add_right,harmonic_exact C q u hu x hx,harmonic_coexact C q u hu y hy,
    zero_add]

theorem decomposition (h : Regular C) (hf : FiniteCohomology C)
    (u : F C q) : ∃ v : Harmonic C q,∃ a w, u = v.val + prev C q a + C.b q w := by
  obtain ⟨w,hw⟩ := split_closed C q h hf u
  obtain ⟨v,a,ha⟩ := closed_split C q h hf _ (projected_cycle C q h u)
  exact ⟨v,a,w,hw.trans (congrArg (· + C.b q w) ha)⟩

theorem direct_sum (h : Regular C) (hf : FiniteCohomology C) :
    IsCompl (Harmonic C q) (Exact C q ⊔ Coexact C q) ∧ Disjoint (Exact C q) (Coexact C q) := by
  refine ⟨⟨perp_disjoint C q (harmonic_rest C q),?_⟩,perp_disjoint C q (exact_coexact C q)⟩
  apply codisjoint_iff.mpr
  apply top_unique
  intro u _
  obtain ⟨v,a,w,he⟩ := decomposition C q h hf u
  exact Submodule.mem_sup.mpr ⟨v.val,v.property,_,Submodule.mem_sup.mpr
    ⟨_,⟨a,rfl⟩,_,⟨w,rfl⟩,rfl⟩,(add_assoc _ _ _).symm.trans he.symm⟩

end ANNS.ChapterIII.FrechetHodge
