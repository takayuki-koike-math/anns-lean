module

public import ANNS.ChapterIII.UnitaryHarmonicSum
public import ANNS.ChapterIII.FormalEnergy
public import ANNS.ChapterIII.SmoothL2Definite

/-! # ANNS III.2.124. The three harmonicity criteria by integration of the adjoint identity -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open AnalyticGeometry AnalyticGeometry.SpaceBundle
open scoped ComplexOrder ComplexConjugate Matrix
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6800
set_option maxHeartbeats 2080000

namespace Hodge
open MeasureTheory HodgeVolume
variable {P} {b : A.Pure n} (g : Fundamental.Metric b) (h : P.Metric)
    (u : P.IsUnitaryFlat)


variable [MeasurableSpace X] [BorelSpace X] [T2Space X] [CompactSpace X]

theorem l2_zero_left (v : P.MixedForm ⊤) : l2 g h 0 v = 0 := by
  have he := l2_sub g h v v (compact_global v)
  rwa [sub_self,sub_self] at he

theorem l2_zero_right (v : P.MixedForm ⊤) : l2 g h v 0 = 0 := by
  rw [l2_symm,l2_zero_left,map_zero]

theorem l2_zero_norm {v : P.MixedForm ⊤} (he : l2Norm g h v ^ 2 = 0) : v = 0 :=
  l2_definite g h (compact_global v) (by rw [l2_self,he,Complex.ofReal_zero])

theorem kernel_energy {D B : Module.End ℂ (P.MixedForm ⊤)} (a : Formal g h D B)
    (v : P.MixedForm ⊤) : (D * B + B * D) v = 0 ↔ D v = 0 ∧ B v = 0 := by
  constructor
  · intro hv
    have e := formal_energy g h (compact_global v) a
    rw [hv,l2_zero_left,eq_comm,Complex.ofReal_eq_zero] at e
    exact ⟨l2_zero_norm g h (by nlinarith [sq_nonneg (l2Norm g h (B v))]),
      l2_zero_norm g h (by nlinarith [sq_nonneg (l2Norm g h (D v))])⟩
  · rintro ⟨hD,hB⟩
    change D (B v) + B (D v) = 0
    rw [hB,hD,map_zero,map_zero,zero_add]

omit [MeasurableSpace X] [BorelSpace X] in
theorem anti_kernel (v : P.MixedForm ⊤) :
    box g h ⊤ v = 0 ↔ anti P ⊤ v = 0 ∧ antiDag g h ⊤ v = 0 := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact kernel_energy g h (anti_formal g h) v

omit [MeasurableSpace X] [BorelSpace X] in
theorem hol_kernel (v : P.MixedForm ⊤) :
    boxPrime g h ⊤ v = 0 ↔ hol h ⊤ v = 0 ∧ holDag g P ⊤ v = 0 := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact kernel_energy g h (hol_formal g h) v

omit [MeasurableSpace X] [BorelSpace X] in
theorem total_kernel (v : P.MixedForm ⊤) :
    totalLaplace g h ⊤ v = 0 ↔ h.connection.D ⊤ v = 0 ∧ totalDag g h ⊤ v = 0 := by
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  exact kernel_energy g h (total_formal g h) v

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
