module

public import ANNS.ChapterIII.MixedHodgeDecomposition
public import ANNS.ChapterIII.CommonHarmonicKernel

/-! # ANNS III.2.125. A closed form splits into its harmonic part and a primitive of the right type -/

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

variable [T2Space X] [CompactSpace X]


theorem closed_anti_split {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (hc : anti P ⊤ v = 0) :
    ∃ z a : P.MixedForm ⊤, box g h ⊤ z = 0 ∧ P.ofDegree p q z.val ∧
      P.ofDegree p (q-1) a.val ∧ (q = 0 → a = 0) ∧ v = z + anti P ⊤ a := by
  obtain ⟨z,a,d,hz,hz',ha,ha',_,e⟩ := mixed_split g h hv
  let := borel X
  let : BorelSpace X := ⟨rfl⟩
  rw [e,map_add,map_add,((anti_kernel g h z).mp hz).1,anti_twice,zero_add,zero_add] at hc
  have hd := coexact_zero g h (anti_formal g h) hc ⟨d,rfl⟩
  rw [hd,add_zero] at e
  exact ⟨z,a,hz,hz',ha,ha',e⟩

variable [MeasurableSpace X] [BorelSpace X]

theorem anti_primitive {v : P.MixedForm ⊤} (hv : P.ofDegree p q v.val)
    (hc : anti P ⊤ v = 0) (ho : harmonicPerp g h v) :
    ∃ a : P.MixedForm ⊤, P.ofDegree p (q-1) a.val ∧ (q = 0 → a = 0) ∧ v = anti P ⊤ a := by
  obtain ⟨z,a,hz,_,ha,ha',e⟩ := closed_anti_split g h hv hc
  have he := ho z hz
  have hd := ((anti_kernel g h z).mp hz).2
  rw [e,l2_add_right g h (compact_global z),
    exact_perp g h (anti_formal g h) hd ⟨a,rfl⟩,add_zero] at he
  rw [l2_definite g h (compact_global z) he,zero_add] at e
  exact ⟨a,ha,ha',e⟩

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
