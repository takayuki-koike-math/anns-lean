module

public import ANNS.ChapterIII.NadelFieldPasting

/-! # ANNS III.2.135. Local agreement of representatives and the mass of the resulting current -/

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

namespace Nadel

open MeasureTheory HodgeVolume
open scoped InnerProductSpace

variable (h : P.Metric)
set_option backward.defeqAttrib.useBackward true

variable (k l : P.Metric)
set_option maxRecDepth 4096


open Multiplier.Growth Plurisubharmonic Plurisubharmonic.Representation
variable {s : P.SingularMetric} {φ ε : X → ℝ} {χ : ℝ → ℝ}

variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
    {v : X → ℝ} {w : ∀ x,Fibre g h n (q+1) x}
open L2Existence
open scoped LinearPMap

open DisplayProbe
open LocalDolbeault Positivity TensorProduct
variable {S : Set X} {a : ℕ → P.Metric} {f : ∀ x,Fibre g h p q x}


variable {ι : Type} (W : ι → Opens X) (cover : ∀ x, ∃ i, x ∈ W i)
    (fields : ι → ∀ x,Fibre g h p q x) {w' : ∀ x,Fibre g h p q x}

include cover in
omit [T2Space X] in
theorem mass_paste (he : ∀ i,∀ᵐ x ∂(dV g).restrict (W i : Set X),f x = fields i x)
    (hm : ∀ i,LocallyIntegrable (fieldMass g h s (fields i)) (dV g)) :
    LocallyIntegrable (fieldMass g h s f) (dV g) := by
  intro x
  obtain ⟨i,hi⟩ := cover x
  obtain ⟨K,hK,hx⟩ := hm i x
  refine ⟨K ∩ (W i : Set X),inter_mem hK ((W i).isOpen.mem_nhds hi),?_⟩
  apply (hx.mono_set inter_subset_left).congr_fun_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_right (he i)] with y hy
  rw [fieldMass,fieldMass,hy]

omit [T2Space X] in
theorem same_describes {T : P.CurrentForm U p q}
    (hf : RegularCoefficients g h f) (hw : RegularCoefficients g h w')
    (ht : Describes g h T f) (he : ∀ᵐ x ∂(dV g).restrict (U : Set X),f x = w' x) :
    Describes g h T w' := by
  intro d hd i
  rw [ht d hd i]
  let a : P.Inside ⊤ := ⟨d,le_top⟩
  have h₁ := same_inside g h he a i
  rw [show (a.val.domain : Set _) ∩ a.val.e.symm ⁻¹' (U : Set X) =
    (a.val.domain : Set _) from inter_eq_left.mpr (fun _ hz => hd hz.2)] at h₁
  apply ContinuousLinearMap.ext
  intro ψ
  rw [hf.apply g h a i ψ,hw.apply g h a i ψ]
  apply integral_congr_ae
  filter_upwards [(ae_restrict_iff' d.domain.isOpen.measurableSet).mp h₁] with z hz
  by_cases hz' : z ∈ d.domain
  · exact congrArg (· * ψ z) (hz hz')
  rw [show ψ z = 0 from ψ.zero_on_compl hz',mul_zero,mul_zero]

include cover in
omit [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X] in
theorem agree_top {v u : P.CurrentForm ⊤ p q}
    (he : ∀ i,P.restrictCurrent p q (show W i ≤ ⊤ from le_top) v =
      P.restrictCurrent p q le_top u) : v = u := by
  have ht : ⊤ ≤ iSup W := fun x _ =>
    Opens.mem_iSup.mpr (cover x)
  apply CurrentForm.ext
  intro d hd i
  refine congrFun (d.local_column_ext W (hd.trans ht) ?_ :
    v.val ⟨d,hd⟩ = u.val ⟨d,hd⟩) i
  intro j
  rw [← v.change _ _ le_top hd (d.cut_le _),← u.change _ _ le_top hd (d.cut_le _)]
  exact congrArg d.takeColumn (he j)


end Nadel

end Hodge

end Presentation

end HolBundle

end ANNS.ChapterIII.ComplexGeometry
