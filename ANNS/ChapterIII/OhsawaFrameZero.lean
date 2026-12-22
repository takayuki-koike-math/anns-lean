module

public import ANNS.ChapterIII.OhsawaContinuation

/-! # ANNS III.2.192. Unique continuation on a connected display via analytic L² coefficients. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2350000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (_root_.Bundle.TotalSpace (H 1) V)] {P : Presentation A V 1}
variable {b : A.Pure n} (g : Fundamental.Metric b) {h k : P.Metric}
variable [MeasurableSpace X] [BorelSpace X] [SigmaCompactSpace X] [T2Space X]
variable {M c : ℝ}
variable {χ : X → ℝ}
local notation "L₀" => ProductBundle.bundle A 1
open Atlas Atlas.Pure
open DisplayProbe
variable {U W : Opens X}

variable {u : L2Forms g h p 0}

theorem zero_on_frame (cpl : g.Complete)
    (hu : (u,0) ∈ (Hodge.dolbeault g h p 0).graph)
    (a : P.Display) (hc : _root_.IsPreconnected (a.domain : Set (H a.dim)))
    (ht : ((a.base : Set X) ∩ W).Nonempty)
    (hw : ∀ᵐ y ∂(dV g).restrict (W : Set X), sectionOf g h u y = 0) :
    ∀ᵐ y ∂(dV g).restrict (a.base : Set X), sectionOf g h u y = 0 := by
  let d : P.Inside ⊤ := ⟨a,le_top⟩
  let T := (a.domain : Set (H a.dim)) ∩ a.e.symm ⁻¹' (W : Set X)
  have ot : IsOpen T := by
    have e : T = (a.domain : Set (H a.dim)) ∩
        (a.e.target ∩ a.e.symm ⁻¹' (W : Set X)) :=
      Set.ext fun z => ⟨fun h => ⟨h.1,h.1.1,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [e]
    exact a.domain.isOpen.inter (a.e.symm.isOpen_inter_preimage W.isOpen)
  have sub : T ⊆ a.domain := inter_subset_left
  obtain ⟨y,hy,hW⟩ := ht
  have ht' : a.e y ∈ T := ⟨a.to_domain hy,by
    change a.e.symm (a.e y) ∈ W
    rwa [a.e.left_inv (a.source hy)]⟩
  have htw : ∀ᵐ z ∂MeasureTheory.volume.restrict T, sectionOf g h u (a.e.symm z) = 0 := by
    filter_upwards [ae_restrict_mem ot.measurableSet,
      ae_restrict_of_ae_restrict_of_subset sub
        (ae_in_display g a ((ae_restrict_iff' W.isOpen.measurableSet).mp hw))] with z hz h
    exact h hz.2
  have hφ := sectionOf_rep g h u
  have cl := (weaklyClosed_iff g h hφ).mpr (graph_zero.mp hu)
  have he (i : Slot a.dim 1 p 0) : ∀ᵐ z ∂MeasureTheory.volume.restrict (a.domain : Set (H a.dim)),
      fieldCoeff g h d (sectionOf g h u) i z = 0 := by
    obtain ⟨F,hF,e⟩ := Represents.analytic_coeff g h hφ cpl cl d i
    have ez : F =ᵐ[MeasureTheory.volume.restrict T] (fun _ => (0 : ℂ)) := by
      filter_upwards [ae_restrict_mem ot.measurableSet,htw,
        ae_restrict_of_ae_restrict_of_subset sub e] with z hz hv hz'
      rw [hz',fieldCoeff_in g h d _ i ⟨z,hz.1⟩]
      exact (congrArg (coefficientAt g h d i ⟨z,hz.1⟩) hv).trans (map_zero _)
    have eq := Measure.eqOn_of_ae_eq ez (hF.continuousOn.mono sub)
      continuousOn_const (by rw [ot.interior_eq]; exact subset_closure)
    have ev : F =ᶠ[𝓝 (a.e y)] fun _ => (0 : ℂ) :=
      Filter.eventually_of_mem (ot.mem_nhds ht') fun _ hz => eq hz
    have eq' := hF.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc ht'.1 ev
    filter_upwards [e,ae_restrict_mem a.domain.isOpen.measurableSet] with z hz hm
    exact hz.symm.trans (eq' hm)
  apply display_ae g a
  filter_upwards [ae_restrict_mem a.domain.isOpen.measurableSet,ae_all_iff.mpr he]
    with z hz hi
  apply Nadel.fibre_ext g h d ⟨z,hz⟩
  intro i
  rw [map_zero]
  exact (fieldCoeff_in g h d _ i ⟨z,hz⟩).symm.trans (hi i)

end ANNS.ChapterIII.Ohsawa.Hartogs
