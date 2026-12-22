module

public import ANNS.ChapterIII.KodairaProjectiveMap
public import ANNS.ChapterIII.BundleSheafIso

/-! # ANNS III.2.136. The actual pullback of the dual tautological line via the evaluation quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed Filter Set
open scoped Topology Classical


namespace KodairaEmbedding

open RankDescent Descent ANNS.ChapterII.Ringed.Descent.Frame
open Modules MonoidalCategory HolBundle
open scoped TensorProduct
set_option maxRecDepth 4096
set_option backward.defeqAttrib.useBackward true


open HolBundle.Presentation ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type}


open ANNS.Projective
open scoped LinearAlgebra.Projectivization
open ProjectiveMetric ProjectiveMetric.QuotientLine
open Function
variable (L : HolBundle.Object A 1)
set_option maxHeartbeats 2100000

open ProjectiveAtlas
variable {L} (σ : H (n+1) →ₗ[ℂ] Global L) {F : X → Space n}

namespace Defines

variable {σ} (h : Defines σ F)

abbrev pullLine := (dualLine n).data.pullObject h.regular

def fiber (x : X) : (pullLine h).V x ≃ₗ[ℂ] L.V x :=
  (fiberEquiv (F x)).symm.trans ((Submodule.quotEquivOfEq _ _ (h x)).trans
    ((atFiber σ x).quotKerEquivOfSurjective (h.generates x)))

theorem fiber_mk (x : X) (v : H (n+1)) :
    h.fiber x (evaluation (F x) v) = ev L x (σ v) := by
  rw [← fiberEquiv_mk]
  let a := (Submodule.quotEquivOfEq _ _ (h x)).trans
    ((atFiber σ x).quotKerEquivOfSurjective (h.generates x))
  exact congrArg a ((fiberEquiv (F x)).symm_apply_apply _)

theorem fiber_column {i : Fin (n+1)} (hi : F x ∈ (display i).base) :
    h.fiber x ((pullLine h).data.write (display i) x (Pi.single 0 1)) =
      ev L x (σ (Pi.single i 1)) := by
  have he : (pullLine h).data.write (display i) x (Pi.single 0 1) =
      evaluation (F x) (Pi.single i 1) := by
    refine (((dualLine n).data.baseCoordinates h.regular).write_eq
      (i := display i) (x := x) hi (Pi.single 0 1)).trans ?_
    exact (((dualLine n).data.localFrame (pivot i)).column hi.2 0).trans
      (class_frame hi.1).symm
  exact (congrArg (h.fiber x) he).trans (h.fiber_mk x _)

theorem fiber_regular : h.pullLine.data.IsMap L.data (fun x => (h.fiber x).toLinearMap) := by
  apply h.pullLine.data.of_operators L.data
  intro z
  obtain ⟨i,hi⟩ := covers (F z)
  obtain ⟨j,hj⟩ := L.data.cover z
  refine ⟨display i,j,hi,hj,?_⟩
  apply good_columns.mpr
  intro k
  have he : L.data.Good (fun w => ev L w (σ (Pi.single i 1))) z := by
    obtain ⟨t,ht⟩ := (L.data.fromSheaf ⊤).surjective (σ (Pi.single i 1))
    rw [← ht]
    exact good_sectionAt L t z
  apply ((L.data.good_iff hj).mp he).congr
  filter_upwards [(h.regular z).1.eventually ((display i).base.isOpen.eventually_mem hi)] with w hw
  rw [Subsingleton.elim k 0]
  exact congrArg (L.data.read j w) (h.fiber_column hw).symm

/-- The evaluation quotient identifies the pullback holomorphically with L.
In particular, the standard coordinate covectors pull back to the given sections. -/
def pullbackIso : h.pullLine.data.Iso L.data :=
  ⟨h.fiber,h.fiber_regular⟩

end Defines

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
