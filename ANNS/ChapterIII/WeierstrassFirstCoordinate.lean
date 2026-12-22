module

public import ANNS.ChapterIII.WeierstrassLinearSystem
public import ANNS.ChapterIII.ProjectivePointLine

/-! # ANNS v1.2 p.516. Vanishing of the first section -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6400
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 260000

open CategoryTheory TopologicalSpace Opposite Set Filter
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent
open ANNS.Projective HolBundle ProjectiveAtlas ProjectiveMetric ProjectiveMetric.QuotientLine
open AnalyticGeometry AnalyticGeometry.CurveIndex
open QuotientCoherence (germAt)
open scoped PeriodPair LinearAlgebra.Projectivization

variable (L : PeriodPair)


attribute [local instance] compactTorus connectedTorus hausdorffTorus
open LocalEquation Fractions Principal Along
open scoped nonZeroDivisors

def side : Fin 2 → Fin 3 := ![0,2]
abbrev patches (i : Fin 2) := patchAt L (side i)

theorem project_zero_iff (z : ℂ) : project L z = 0 ↔ z ∈ L.lattice := by
  change project L z = project L 0 ↔ _
  rw [project,project,QuotientAddGroup.eq_iff_sub_mem,sub_zero]
  rfl

theorem finite_patch (p : Torus L) : p ∈ patchAt L 0 ↔ p ≠ 0 := by
  obtain ⟨z,rfl⟩ := project_surjective L p
  simp only [on_patch,ne_eq,project_zero_iff]
  by_cases hz : z ∈ L.lattice <;> simp [coordinates,hz]

theorem zero_patch : (0 : Torus L) ∈ patchAt L 2 := by
  change project L 0 ∈ patchAt L 2
  rw [on_patch]
  simp [coordinates]

theorem two_patches : iSup (patches L) = ⊤ := by
  apply top_unique
  intro p _
  apply Opens.mem_iSup.mpr
  by_cases hp : p = 0
  · subst p
    exact ⟨1,zero_patch L⟩
  exact ⟨0,(finite_patch L p).mpr hp⟩

theorem entry_zero_iff (p : patchAt L 2) :
    entry L 2 0 p.val = 0 ↔ p.val = 0 := by
  obtain ⟨p,hp⟩ := p
  obtain ⟨z,rfl⟩ := project_surjective L p
  change entry L 2 0 (project L z) = 0 ↔ project L z = 0
  have he := (on_patch L 2 z).mp hp
  rw [entry_project,project_zero_iff,div_eq_zero_iff,or_iff_left he]
  by_cases hz : z ∈ L.lattice <;> simp [coordinates,hz]

def firstEntry : (torusAtlas L).Ring (patchAt L 2) :=
  Atlas.ofGood _ _ _ (fun _ hx ↦ entry_good L 2 0 hx)

theorem entry_unit (p : patchAt L 2) :
    IsUnit (germAt (surface L) p.property (firstEntry L)) ↔ p.val ≠ 0 := by
  rw [← not_iff_not,not_not]
  exact ((surface L).value_eq_zero p (firstEntry L)).symm.trans
    ((congrArg (· = 0) (Atlas.value (A := torusAtlas L) (firstEntry L) p)).to_iff.trans
      (entry_zero_iff L p))

theorem entry_near_origin :
    ∀ᶠ z in 𝓝 (0:ℂ), entry L 2 0 (project L z) * Y₀ L z = z ^ 3 := by
  filter_upwards [L.compl_lattice_sdiff_singleton_mem_nhds (0:ℂ),Y₀_ne L] with z hz hy
  rw [entry_project]
  by_cases h : z = 0
  · subst z
    simp [coordinates]
  have ha : z ∉ L.lattice := fun he ↦ hz ⟨he,h⟩
  rw [Y₀_eq L h] at hy ⊢
  have hb : ℘'[L] z ≠ 0 := right_ne_zero_of_mul hy
  simp [coordinates,ha]
  field_simp

theorem entry_parameter :
    ∀ᶠ p in 𝓝 (0 : Torus L),
      entry L 2 0 p * Y₀ L (parameter L 0 p) = (parameter L 0 p)^3 := by
  have h : ∀ᶠ p in 𝓝 (project L 0),
      entry L 2 0 (project L (parameter L 0 p)) * Y₀ L (parameter L 0 p) =
        (parameter L 0 p)^3 :=
    (parameter_good L 0).continuousAt.eventually (by rw [parameter_self]; exact entry_near_origin L)
  filter_upwards [h,(window L 0).open_source.eventually_mem (window_mem L 0)] with p hp he
  rwa [parameter_project L 0 he] at hp

end ANNS.ChapterIII.ComplexGeometry.WeierstrassPlane
