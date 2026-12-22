module

public import ANNS.ChapterIII.KodairaPullMetric

/-! # ANNS III.2.136. The weight of a tensor power in an adapted frame in arbitrary dimension -/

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

open Hodge Plurisubharmonic Plurisubharmonic.Strict
open scoped ContDiff ComplexOrder
variable (h : L.data.Metric)


theorem zeroWeight (u : L.data.IsUnitaryFlat) (x : X) :
    ∃ d : L.data.Display,x ∈ d.base ∧ ∀ᶠ y in 𝓝 x,u.metric.weight d y = 0 := by
  obtain ⟨i,hi⟩ := L.data.cover x
  let d := L.data.display (A.chart x) (A.admits_chart x) (L.data.localFrame i)
  refine ⟨d,⟨A.mem x,hi⟩,?_⟩
  filter_upwards [(L.data.U i).isOpen.eventually_mem hi] with y hy
  have he : u.metric.form y (d.basisVector y 0) (d.basisVector y 0) = 1 := by
    change u.metric.form y ((L.data.localFrame i).write y (Pi.single 0 1))
      ((L.data.localFrame i).write y (Pi.single 0 1)) = _
    rw [u.orthonormal i hy,L.data.write_localFrame hy,L.data.read_write hy,
      OneOne.h_matrix,Matrix.one_mulVec]
    simp [dotProduct,Pi.single_apply]
  rw [Presentation.Metric.weight,Presentation.Metric.lengthSq,he,Complex.one_re,Real.log_one,neg_zero]

variable [T2Space X] [ParacompactSpace X]

theorem powerWeight (d : L.data.Display) (hx : x ∈ d.base) (m : ℕ) :
    ∃ a : (HolBundle.Line.power L m).data.Display,x ∈ a.base ∧
      ∀ᶠ y in 𝓝 x,(powerMetric L h m).weight a y = (m : ℝ) * h.weight d y := by
  induction m with
  | zero =>
    obtain ⟨a,ha,he⟩ := zeroWeight (HolBundle.Line.trivial A) (IsUnitaryFlat.trivial A 1) x
    refine ⟨a,ha,?_⟩
    filter_upwards [he] with y hy
    rw [Nat.cast_zero,zero_mul]
    exact hy
  | succ m ih =>
    obtain ⟨a,ha,he⟩ := ih
    let M := HolBundle.Line.power L m
    refine ⟨combined M L a d,⟨ha,hx⟩,?_⟩
    filter_upwards [he,a.base.isOpen.eventually_mem ha,d.base.isOpen.eventually_mem hx]
      with y hy h₁ h₂
    have he' := product_weight M L a d (powerMetric L h m) h
      (HolBundle.Line.tensor M L).data.metric_exists.some h₁ h₂
    rw [hy] at he'
    rw [Nat.cast_succ,add_mul,one_mul]
    exact he'

end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
