module

public import ANNS.ChapterIII.ProjectiveCoverEpi

/-! # ANNS III.2.128. The cover by the last affine chart and the complement of its centre -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

abbrev Ambient (n : ℕ) := ℙ ℂ (H n × ℂ)
def puncture (n : ℕ) : Set (Ambient n) := {p | p.rep.1 ≠ 0}
def affine (n : ℕ) : Set (Ambient n) := chartDomain (ContinuousLinearMap.snd ℂ (H n) ℂ)

theorem mem_puncture (v : H n × ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ puncture n ↔ v.1 ≠ 0 := by
  obtain ⟨c,hc⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  change (Projectivization.mk ℂ v hv).rep.1 ≠ 0 ↔ _
  rw [← hc]
  simp [Units.smul_def,c.ne_zero]

theorem open_puncture (n : ℕ) : IsOpen (puncture n) := by
  apply Projectivization.isQuotientMap_mk'.isOpen_preimage.mp
  have h : (Projectivization.mk' ℂ : {v : H n × ℂ // v ≠ 0} → Ambient n) ⁻¹' puncture n =
      {v | v.val.1 ≠ 0} := Set.ext fun v ↦ mem_puncture v.val v.property
  rw [h]
  exact isOpen_ne.preimage (continuous_fst.comp continuous_subtypeVal)

theorem open_affine (n : ℕ) : IsOpen (affine n) := isOpen_chartDomain _

theorem cover (n : ℕ) : puncture n ∪ affine n = univ := by
  apply Set.eq_univ_of_forall
  intro p
  induction p using Projectivization.ind with | h v hv =>
  rw [Set.mem_union,mem_puncture,affine,mem_chartDomain_mk]
  exact or_iff_not_imp_left.mpr fun h ↦ fun k ↦ hv (Prod.ext (not_not.mp h) k)

def chart (n : ℕ) : affine n ≃ₜ H n := productChart

theorem chart_inverse (v : H n) : ((chart n).symm v).val =
    Projectivization.mk ℂ (v,(1:ℂ)) (by simp) := rfl

end ANNS.ChapterIII.ProjectiveTopology
