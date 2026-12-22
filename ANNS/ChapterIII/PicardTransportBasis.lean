module

public import ANNS.ChapterIII.PicardLatticeProjection
public import ANNS.ChapterIII.PicardIntegralLattice

/-! # ANNS III.2.138. Transporting real periods to an arbitrary finite-dimensional complex coordinate system -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 220000

open Set Filter Function
open scoped Topology Classical
namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus

open ANNS ANNS.ChapterIII.ComplexTangent Topology
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m n : ℕ}
    (L : AddSubgroup V) (e : V ≃ₗ[ℂ] H n)


open ANNS.ChapterIII.UedaEstimate ANNS.ChapterIII.UedaEstimate.Cech
attribute [local instance] realModule
variable [Module ℝ V] [IsScalarTower ℝ ℂ V]
    {X : TopCat.{0}} (j : Class X ℝ ≃ₗ[ℝ] V)

def liftEquiv : Class X ℝ ≃ₗ[ℝ] H n := j.trans (e.restrictScalars ℝ)

theorem kernel_lift (h : ∀ z,j z ∈ L ↔ onClass X turn z = 0) :
    (projection L e).ker = periodImage (liftEquiv e j) := by
  ext z
  rw [mem_kernel,periodImage_iff]
  let x := (liftEquiv e j).symm z
  have hx : j x = e.symm z := j.apply_symm_apply _
  rw [← hx,h]

theorem lift_lattice [T2Space X] [CompactSpace X] (A : Atlas X)
    (h : ∀ z,j z ∈ L ↔ onClass X turn z = 0) : Lattice L e := by
  unfold Lattice
  rw [kernel_lift L e j h]
  exact full_integral_lattice A (liftEquiv e j)

theorem basis_on_space (h : Lattice L e) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ (H n))) ℝ V,
      Submodule.span ℤ (Set.range b) = L.toIntSubmodule := by
  obtain ⟨b,hb⟩ := h
  let f := e.symm.restrictScalars ℝ
  refine ⟨b.map f,?_⟩
  have hr : Set.range (b.map f) = f '' Set.range b := by
    rw [← Set.range_comp]
    rfl
  let a := f.toLinearMap.restrictScalars ℤ
  rw [hr,show f '' Set.range b = a '' Set.range b from rfl,← Submodule.map_span,hb]
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (mem_kernel L e x).mp hx
  · intro hz
    exact ⟨e z,(mem_kernel L e _).mpr (by rw [e.symm_apply_apply]; exact hz),e.symm_apply_apply z⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Picard.Torus
