module

public import ANNS.ChapterIII.OhsawaSmoothField

/-! # ANNS III.2.196. A square integrable smooth form agrees with its Hilbert realization as a current. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2560000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.ClosedRange

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open HolBundle HolBundle.Presentation Bidegree Bidegree.WithFrame
open Bidegree.WithFrame.Connection Bidegree.FiberHodge OneOne
open scoped TensorProduct Bundle InnerProductSpace LinearPMap
open Hodge MeasureTheory HodgeVolume GraphCore L2Existence
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n p q r : ℕ}
variable {Ω : Opens (H n)}
open LocalDolbeault
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (Bundle.TotalSpace (H 1) V)]
variable {P : Presentation A V 1}
open ANNS.NonnegativeCohomology Dolbeault
variable [SigmaCompactSpace X] [T2Space X] {b : A.Pure n}
variable [MeasurableSpace X] [BorelSpace X]
variable (g : Fundamental.Metric b) (h : P.Metric)
open DisplayProbe Positivity TensorProduct
variable {φ : X → ℝ} {v : P.Form ⊤ p q}
local notation "ι₀" => P.asMixed ⊤ p q

theorem smoothField_measurable (v : P.Form ⊤ p q) : TestMeasurable g h (smoothField g h v) := by
  intro t
  have e (x : X) : ⟪smoothField g h v x,atFibre g h p q x t⟫_ℂ = point g h t.val (ι₀ v) x := by
    rw [smoothField,atFibre_inner]
    let c := atPointCut P b x
    change point g h t.val (c.smooth.form.wedge (ι₀ v)) x = _
    rw [point_multiple',show (c.val x : ℂ) = 1 from atPointCut_one P b x,map_one,one_mul]
  simp only [e]
  exact (point_continuous g h t.val (ι₀ v)).aestronglyMeasurable

theorem smooth_coordinate (a : P.Inside ⊤) (i : Slot a.val.dim 1 p q)
    {u : L2Forms g h p q} (hu : Represents g h u (smoothField g h v)) :
    coordinateDistr g h a i u =
      smoothDistr a.val.domain (readCoeff i.2.1 i.2.2 (v.val a i.1)) := by
  rw [coordinateDistr_apply g h a i hu]
  apply ContinuousLinearMap.ext
  intro ψ
  rw [Represents.coeffDistribution_apply g h a hu i,smoothDistr_apply]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ a.val.domain
  · let w : a.val.domain := ⟨z,hz⟩
    have e : fieldCoeff g h a (smoothField g h v) i z = coord i (values (ι₀ v) a w) := by
      rw [← localTest_values b v a w]
      exact (fieldCoeff_in g h a _ i w).trans (coefficientAt_apply g h a i w (localTest b v _))
    rw [e]
    exact congrArg (· * ψ z)
      (component_eval (v.val a i.1) ((exteriorBasis _).coord (code i.2.1 i.2.2)) z).symm
  simp [ψ.zero_on_compl hz]

theorem smooth_rep_current {u : L2Forms g h p q} (hu : Represents g h u (smoothField g h v)) :
    asDistribution g h p q u = P.embedForm ⊤ p q v := by
  apply CurrentForm.ext
  intro d hd i
  let a : P.Inside ⊤ := ⟨d,hd⟩
  change l2Column g h a u i = asCurrent a.val.domain (v.val a i)
  have e := congrArg (asCurrent a.val.domain) (formula_93 (v.property.2 a.val a.property i))
  rw [← e]
  simp only [l2Column,writeCoeffs,smooth_coordinate g h a _ hu,
    asCurrent,map_sum,map_tmul,LinearMap.id_apply]

theorem smooth_l2 (v : P.Form ⊤ p q)
    (d : Integrable (fun x => (point g h (ι₀ v) (ι₀ v) x).re) (dV g)) :
    ∃ u, asDistribution g h p q u = P.embedForm ⊤ p q v := by
  obtain ⟨u,t⟩ := (represents_iff g h).mpr
    ⟨smoothField_measurable g h v,by simpa only [smoothField_norm] using d⟩
  exact ⟨u,smooth_rep_current g h t⟩

end ANNS.ChapterIII.Ohsawa.ClosedRange
