module

public import Oka.SphereInversion

/-! Two affine charts and the complex one-manifold structure on the projective line. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProjectiveLine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000



/-- false gives the affine chart. The pole is the origin of the other chart. -/
def param : Bool → ℂ → P
  | false => (↑)
  | true => reciprocal

theorem param_open (b : Bool) : Topology.IsOpenEmbedding (param b) := by
  cases b
  · exact OnePoint.isOpenEmbedding_coe
  · exact inversion.isOpenEmbedding.comp OnePoint.isOpenEmbedding_coe

def patch (b : Bool) : OpenPartialHomeomorph ℂ P :=
  (param_open b).toOpenPartialHomeomorph (param b)

@[simp] theorem patch_source (b : Bool) : (patch b).source = univ := rfl
theorem patch_target (b : Bool) : (patch b).target = range (param b) :=
  Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target _ _
theorem patch_apply (b : Bool) (z : ℂ) : patch b z = param b z := rfl
@[simp] theorem read_param (b : Bool) (z : ℂ) :
    (patch b).symm (param b z) = z := (patch b).left_inv (mem_univ z)

@[simp] theorem param_false (z : ℂ) : param false z = (↑z : P) := rfl
@[simp] theorem param_true_zero : param true 0 = pole := swap_origin
theorem param_true (z : ℂ) (h : z ≠ 0) : param true z = (↑(z⁻¹) : P) :=
  reciprocal_ne z h

theorem flip_param (b : Bool) (z : ℂ) (h : z ≠ 0) :
    param (!b) (z⁻¹) = param b z := by
  cases b
  · exact (param_true _ (inv_ne_zero h)).trans (congrArg ((↑) : ℂ → P) (inv_inv z))
  · exact (param_true _ h).symm

theorem missing (b : Bool) : param b 0 ∉ range (param (!b)) := by
  cases b
  · rintro ⟨z,hz⟩
    by_cases h : z = 0
    · subst z
      exact OnePoint.infty_ne_coe 0 (param_true_zero.symm.trans hz)
    exact inv_ne_zero h (OnePoint.coe_injective ((param_true z h).symm.trans hz))
  · rintro ⟨z,hz⟩
    exact OnePoint.coe_ne_infty z (hz.trans param_true_zero)

theorem cover : (⋃ b, range (param b)) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  induction x using OnePoint.rec with
  | infty => exact mem_iUnion.mpr ⟨true,0,param_true_zero⟩
  | coe z => exact mem_iUnion.mpr ⟨false,z,rfl⟩

scoped instance countable : SecondCountableTopology P := by
  let _ : ∀ b : Bool, SecondCountableTopology (range (param b)) :=
    fun b => (param_open b).isEmbedding.toHomeomorph.symm.secondCountableTopology
  exact secondCountableTopology_of_countable_cover (fun b => (param_open b).isOpen_range) cover

def side (x : P) := x.elim true (fun _ => false)

theorem side_mem (x : P) : x ∈ (patch (side x)).target := by
  rw [patch_target]
  induction x using OnePoint.rec with
  | infty => exact ⟨0,param_true_zero⟩
  | coe z => exact ⟨z,rfl⟩

scoped instance charted : ChartedSpace ℂ P where
  atlas := range (fun b => (patch b).symm)
  chartAt x := (patch (side x)).symm
  mem_chart_source x := side_mem x
  chart_mem_atlas x := ⟨side x,rfl⟩

theorem chart_mem (b : Bool) : (patch b).symm ∈ atlas ℂ P := ⟨b,rfl⟩

theorem transition (b c : Bool) :
    ContDiffOn ℂ ∞ (fun z => (patch c).symm (param b z))
      {z | param b z ∈ range (param c)} := by
  by_cases e : b = c
  · subst c
    exact contDiffOn_id.congr fun z _ => read_param b z
  have eq : c = !b := by cases b <;> cases c <;> simp_all
  subst c
  have hn (z : ℂ) (hz : param b z ∈ range (param (!b))) : z ≠ 0 :=
    fun h => missing b (h ▸ hz)
  apply (contDiffOn_id.inv (s := {z | param b z ∈ range (param (!b))}) hn).congr
  intro z hz
  rw [← flip_param b z (hn z hz),read_param]
  rfl

scoped instance complexManifold : IsManifold 𝓘(ℂ) ∞ P := by
  apply isManifold_of_contDiffOn
  rintro _ _ ⟨b,rfl⟩ ⟨c,rfl⟩
  refine (transition b c).mono ?_
  intro z hz
  have h : param b z ∈ (patch c).target := hz.1.2
  rwa [patch_target] at h

end Oka.Grauert.ProjectiveLine
