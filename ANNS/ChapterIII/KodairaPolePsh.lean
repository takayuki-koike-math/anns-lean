module

public import ANNS.ChapterIII.KodairaChartWeight
public import ANNS.ChapterIII.PshAtlasIntegrability

/-! # ANNS III.2.136. The plurisubharmonic chart model and its finite representative -/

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


open Hodge OneOne Bidegree.FiberHodge
open scoped ComplexOrder ContDiff Matrix
variable {G R : OneOne.Mat n} {C D : ℝ}


open Plurisubharmonic Plurisubharmonic.Strict Plurisubharmonic.PotentialCurrent
open ComplexTangent Levi Wirtinger Hypersurface
open MeasureTheory HodgeVolume PointBlowup Multiplier

namespace PolePatch

variable (P : PolePatch A n) {α : ℝ} {p y : X} {t : ℂ}


def singular (p y : X) : WithBot ℝ := Poles.potential (P.d y - P.d p)

theorem singular_psh [Nonempty (Fin n)] (p : X) : A.PshOn (P.singular p) P.d.source := by
  intro y hy
  apply (psh_iff P.chart hy).mpr
  have ha : ∀ i : Fin n, AnalyticOnNhd ℂ (fun z : H n => z i - P.d p i) P.d.target :=
    fun i z _ => ((ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt z).sub analyticAt_const
  refine ⟨_,P.d.open_target,P.d.map_source hy,
    (Poles.log_sum_psh P.d.open_target _ ha).congr P.d.open_target ?_⟩
  intro z hz
  simp only [Function.comp_apply,singular,P.d.right_inv hz]
  rfl

theorem singular_real (p y : X) :
    Plurisubharmonic.realValue (P.singular p) y = logarithm (P.d p) 0 (P.d y) := by
  simp only [Plurisubharmonic.realValue,singular,Poles.potential,logarithm,
    norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add]
  change (if Poles.sumSq (P.d y - P.d p) = 0 then ⊥ else
      (↑(Real.log (Poles.sumSq (P.d y - P.d p))) : WithBot ℝ)).unbotD 0 =
      Real.log (Poles.sumSq (P.d y - P.d p))
  split_ifs with h
  · simp [h]
  rfl

variable (Q : PolePatch A (n+1))

theorem finite_dense (p : X) (hy : y ∈ Q.d.source) :
    y ∈ closure {x | Q.singular p x ≠ ⊥} := by
  apply (closure_coords (a := ⟨n+1,Q.d⟩) hy).mp
  apply dense_finite Q.d.open_target (μ := volume) _ (Q.d.map_source hy)
  have he : ∀ᵐ z : H (n+1),z ≠ Q.d p := by
    rw [MeasureTheory.ae_iff]
    simp
  filter_upwards [ae_restrict_mem Q.d.open_target.measurableSet,ae_restrict_of_ae he]
      with z hz hne
  change Poles.potential (Q.d (Q.d.symm z) - Q.d p) ≠ ⊥
  rw [Q.d.right_inv hz]
  exact fun h => hne (sub_eq_zero.mp (funext (Poles.pole.mp h)))
end PolePatch

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
