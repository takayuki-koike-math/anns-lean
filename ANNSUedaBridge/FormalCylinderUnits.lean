module

public import ANNSUedaBridge.FormalCylinderEvaluation

/-! # ANNS IV.2.10. Inversion on a neighborhood and the intrinsic vanishing ideal -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

open ANNS.FormalPowerSeries

theorem slice_le (r : ℕ) : sliceOpen W r ≤ sliceOpen V r ↔ W ≤ V :=
  ⟨fun h x b => (mem_slice (r:=r) x).mp (h ((mem_slice x).mpr b)),
    fun h _ b => h b⟩

theorem local_inverse (s : Series V r) (z : V)
    (h : (MvPowerSeries.constantCoeff s).val z ≠ 0) :
    ∃ (W : Opens U) (i : W ⟶ V), z.val ∈ W ∧
      ∃ t : Series W r, restrictSeries r i s * t = 1 := by
  obtain ⟨A,i,b,u⟩ := RingedSpace.isUnit_res_of_isUnit_germ
    (X:=(space U r).space.toRingedSpace) (sliceOpen V r) (sections V r s)
    (up r z).val (up r z).property ((germ_unit s z).mpr h)
  obtain ⟨W,rfl⟩ := slice_onto U r A
  let k : W ⟶ V := homOfLE ((slice_le r).mp i.le)
  refine ⟨W,k,(mem_slice z.val).mp b,?_⟩
  have t : IsUnit (Model.restrict (equations U r) (sliceMap r k) (sections V r s)) := u
  rw [sections_natural,isUnit_map_iff] at t
  exact ⟨↑t.unit⁻¹,t.unit.val_inv⟩

abbrev vanishing (V : Opens U) (r : ℕ) : Ideal (Sec V r) :=
  (Intrinsic.ideal (space U r)).onOpen (sliceOpen V r)

abbrev variableIdeal (V : Opens U) (r : ℕ) : Ideal (Series V r) :=
  variablesIdeal (Fin r) (HolRing V)

theorem vanishes_iff (s : Series V r) :
    sections V r s ∈ vanishing V r ↔ MvPowerSeries.constantCoeff s = 0 := by
  rw [vanishing,Intrinsic.sections]
  constructor
  · intro h
    refine Subtype.ext (funext fun z => ?_)
    exact (value s z).symm.trans (h (up r z))
  · intro h p
    obtain ⟨z,rfl⟩ := up_surjective V r p
    rw [value,h]
    rfl

theorem variables_iff (s : Series V r) :
    sections V r s ∈ vanishing V r ↔ s ∈ variableIdeal V r := by
  rw [vanishes_iff,variableIdeal,variablesIdeal_eq_kernel,RingHom.mem_ker]

theorem variables_map (V : Opens U) (r : ℕ) :
    (variableIdeal V r).map (sections V r).toRingHom = vanishing V r := by
  ext t
  obtain ⟨s,rfl⟩ := (sections V r).surjective t
  rw [Ideal.mem_map_iff_of_surjective (sections V r).toRingHom (sections V r).surjective,
    variables_iff]
  exact ⟨fun ⟨u,hu,h⟩ => (sections V r).injective h ▸ hu,fun h => ⟨s,h,rfl⟩⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
