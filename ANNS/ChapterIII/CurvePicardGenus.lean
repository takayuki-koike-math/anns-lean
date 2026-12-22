module

public import ANNS.ChapterIII.PicardTorusTheorem
public import ANNS.ChapterIII.SurfaceHodgeNumbers

/-! # ANNS III.2.141. Genus, complex dimension and the rank of the period lattice -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5400
open HolBundle HolBundle.Presentation HolBundle.Presentation.Hodge
open HolBundle.Presentation.Dolbeault
open Picard.Torus (complexOnO realOnO towerOnO)
attribute [local instance] complexOnO realOnO towerOnO
variable {X : Type} [TopologicalSpace X] [T2Space X] {A : Atlas X}

open scoped ContinuousMap
open ANNS.AlgebraicTopology
variable [CompactSpace X] [SecondCountableTopology X] [PathConnectedSpace X]
    {b : A.Pure 1} (g : Fundamental.Metric b)
    (h : IsComplexSpace A.object)
    {m : ℕ} (e : X ≃ₕ Cell.Surface.Model m)


include g e in
theorem genus :
    Torus.IsTorus (periodGroup A.object) (formula_194 h) m ∧
    ∃ β : Module.Basis (Fin (2 * m)) ℝ (Hs (O A.object) 1),
      Submodule.span ℤ (Set.range β) = (periodGroup A.object).toIntSubmodule := by
  obtain ⟨ht,hl,_⟩ := Torus.proposition_2_138 g g.kahler_curve h
  rw [(DeRham.example_2_127 g e).2.1] at ht hl
  exact ⟨ht,hl⟩

section
variable {V : Type} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (β : Module.Basis (Fin k) ℝ V) (i : Fin k)

theorem half_not_period : (1/2:ℝ) • β i ∉ Submodule.span ℤ (Set.range β) := by
  intro hx
  obtain ⟨a,ha⟩ := (β.mem_span_iff_repr_mem ℤ _).mp hx i
  have hv : (a:ℝ) = 1/2 := by simpa using ha
  have hp : 0 < (a:ℝ) := by rw [hv]; norm_num
  have hq : (a:ℝ) < 1 := by rw [hv]; norm_num
  have hp' : 0 < a := by exact_mod_cast hp
  have hq' : a < 1 := by exact_mod_cast hq
  omega

end

include g e in
theorem two_torsion (hm : 0 < m) :
    ∃ z : Pic0 h, z ≠ 0 ∧ z + z = 0 := by
  obtain ⟨β,hβ⟩ := (genus g h e).2
  let i : Fin (2*m) := ⟨0,by omega⟩
  let x := (1/2:ℝ) • β i
  refine ⟨periodMap h x,fun h₀ => ?_,?_⟩
  · have hk : x ∈ (periodMap h).ker := h₀
    rw [periodMap_kernel] at hk
    apply half_not_period β i
    rw [hβ]
    exact hk
  · rw [← map_add]
    change x + x ∈ (periodMap h).ker
    rw [periodMap_kernel]
    change x + x ∈ (periodGroup A.object).toIntSubmodule
    rw [← hβ,show x + x = β i by
      rw [show x = (1/2:ℝ) • β i from rfl,← add_smul,show (1/2:ℝ) + 1/2 = 1 by norm_num,one_smul]]
    exact Submodule.subset_span (Set.mem_range_self _)

include g e in
theorem positive_genus (hm : 0 < m) : Nontrivial (Pic0 h) := by
  obtain ⟨z,hz,_⟩ := two_torsion g h e hm
  exact ⟨z,0,hz⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Curve