module

public import ANNSUedaBridge.FormalCylinderSheafLimit

/-! # ANNS IV.2.10. The series sheaf on an arbitrary open subset of complex space, p. 611 -/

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

/-- The model of IV.2.10 on the space U. The displayed sheaf is the actual
coefficientwise power series sheaf. No conditions on the size, connectedness
or Stein property of the open are required. -/
theorem example_2_10 (U : Opens (E d)) (r : ℕ) :
    Intrinsic.IsFormal (space U r) ∧
    Nonempty (U ≃ₜ (space U r).space) ∧
    Nonempty (sheaf U r ≅ directImage U r) ∧
    (∀ n, IsComplexSpace (orderSpace U r n) ∧
      Nonempty (Intrinsic.stage (space U r) n ≅ orderSpace U r n)) ∧
    Nonempty (CategoryTheory.Limits.IsLimit (cone U r)) :=
  ⟨formal U r,⟨center U r⟩,⟨sheafIso U r⟩,fun n =>
    ⟨order_complex U r n,⟨finiteStage U r n⟩⟩,⟨isLimit U r⟩⟩

/-- The formula on every open V, with its value ideal, finite quotients and
compatible series. All the sections here use exactly the same V. -/
theorem example_2_10_sections (V : Opens U) (r : ℕ) :
    Nonempty (MvPowerSeries (Fin r) (HolRing V) ≃+*
      Ringed.Sections (space U r).space (sliceOpen V r)) ∧
    (variableIdeal V r).map (sections V r).toRingHom = vanishing V r ∧
    (∀ n : ℕ, Nonempty ((Series V r ⧸ variableIdeal V r ^ (n+1)) ≃+* FiniteSec V r n)) ∧
    (∀ s : Series V r, ∀ z : V, (space U r).value (up r z) (sections V r s) =
      (MvPowerSeries.constantCoeff s).val z) ∧
    (∀ t : ∀ n, FiniteSec V r n, Compatible t ↔
      ∃! s : Series V r, ∀ n, projectionJet V r n s = t n) ∧
    Bijective (Tower.of (vanishing V r)) :=
  ⟨⟨sections V r⟩,variables_map V r,fun n => ⟨finite V r n⟩,
    value,compatible_iff,section_complete V r⟩

theorem example_2_10_local (s : Series V r) (z : V) :
    Nonempty ((space U r).space.residueField (up r z).val ≃+* ℂ) ∧
    (IsUnit (germAt (space U r) (up r z).property (sections V r s)) ↔
      (MvPowerSeries.constantCoeff s).val z ≠ 0) ∧
    ((MvPowerSeries.constantCoeff s).val z ≠ 0 →
      ∃ (W : Opens U) (i : W ⟶ V), z.val ∈ W ∧
        ∃ t : Series W r, restrictSeries r i s * t = 1) :=
  ⟨⟨((space U r).residueEquiv (up r z).val).symm⟩,germ_unit s z,local_inverse s z⟩

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
