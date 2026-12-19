module

public import ANNS.ChapterIII.WeightedTopPairing
public import ANNS.ChapterIII.TestScalarAction

/-! # ANNS III.2.113. Ratios and comparison of smooth metrics of a line bundle -/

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
    [TopologicalSpace (TotalSpace (H 1) V)]

namespace Presentation

variable (P : Presentation A V 1)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped ComplexOrder ComplexConjugate

variable {P} {b : A.Pure n} (g : Fundamental.Metric b)

namespace Hodge

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096

theorem ratio_mul (x : X) :
    h.ratio k x * k.ratio l x = h.ratio l x := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  rw [h.ratio_apply k a ha,k.ratio_apply l a ha,h.ratio_apply l a ha,mul_comm]
  exact div_mul_div_cancel₀ (k.lengthSq_pos a ha).ne'

theorem ratio_self (x : X) : h.ratio h x = 1 := by
  obtain ⟨a,ha⟩ := P.displays_cover x
  rw [h.ratio_apply h a ha,div_self (h.lengthSq_pos a ha).ne']

theorem ratio_inv (x : X) : h.ratio k x * k.ratio h x = 1 := by
  rw [ratio_mul,ratio_self]

theorem ratio_smooth : P.SmoothReal ⊤ (h.ratio k) := by
  intro a
  exact ((h.psi_smooth k a.val).neg.exp).congr (fun z _ ↦ (h.exp_psi k _).symm)

theorem ratio_cont : Continuous (h.ratio k) := by
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  obtain ⟨a,hx⟩ := P.displays_cover x
  have hc := ((ratio_smooth h k ⟨a,le_top⟩).continuousOn.continuousAt
    (a.domain.isOpen.mem_nhds (a.to_domain hx))).comp (a.e.continuousAt (a.source hx))
  apply hc.congr_of_eventuallyEq
  filter_upwards [a.e.eventually_left_inverse (a.source hx)] with y hy
  simp only [Function.comp_apply,hy]

/-- h ≤ k on each fibre. -/
def Lighter (h k : P.Metric) : Prop := ∀ x,k.ratio h x ≤ 1

theorem Lighter.refl (h : P.Metric) : Lighter h h := fun x ↦ (ratio_self h x).le

theorem Lighter.trans {h k l : P.Metric} (a : Lighter h k) (b : Lighter k l) : Lighter h l :=
  fun x ↦ (ratio_mul l k h x).symm.trans_le
    ((mul_le_of_le_one_right (l.ratio_pos k x).le (a x)).trans (b x))

theorem Lighter.le {h k : P.Metric} (ha : Lighter h k) (x : X) (l : P.Metric) :
    l.ratio h x ≤ l.ratio k x := by
  rw [← ratio_mul l k h x]
  exact mul_le_of_le_one_right (l.ratio_pos k x).le (ha x)

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
