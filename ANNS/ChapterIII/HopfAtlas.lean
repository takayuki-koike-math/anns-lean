module

public import ANNS.ChapterIII.HopfCoordinates
public import ANNS.ChapterIII.HopfSphere

/-! # ANNS III.2.129. The complex surface obtained by the diagonal contraction -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

open ComplexGeometry Filter

theorem transition (p q : P) (z : Space ha hb) (hp : z ∈ (localChart ha hb p).e.source)
    (hq : z ∈ (localChart ha hb q).e.source) :
    Chart.RegularAt (localChart ha hb p) (localChart ha hb q) id z := by
  obtain ⟨k,hk⟩ := change_lift ha hb p q z hp.1 hq.1
  let e := (localChart ha hb p).e
  let f := (localChart ha hb q).e
  have h : AnalyticAt ℂ (fun u : H 2 ↦ ((a^k : ℝ):ℂ) • u) (e z) :=
    (((a^k : ℝ):ℂ) • ContinuousLinearMap.id ℂ (H 2)).analyticAt _
  refine ⟨continuousAt_id,h.congr ?_⟩
  filter_upwards [e.open_target.mem_nhds (e.map_source hp),
    (e.tendsto_symm hp).eventually hk] with u hu he
  change ((a^k : ℝ):ℂ) • u = f (e.symm u)
  have hd : f (e.symm u) = ((a^k : ℝ):ℂ) • e (e.symm u) := by
    change ambient ((slice ha hb q).symm (e.symm u)).val =
      ((a^k : ℝ):ℂ) • ambient ((slice ha hb p).symm (e.symm u)).val
    rw [← he]
    change ambient ((a^k : ℝ) • _) = _
    rw [← Complex.coe_smul,map_smul]
  rw [hd,e.right_inv hu]

def rep (z : Space ha hb) := Quotient.out z

def atlas (ha : 0 < a) (hb : a < 1) : Atlas (Space ha hb) where
  chart z := localChart ha hb (rep ha hb z)
  mem z := by
    have h := chart_mem ha hb (rep ha hb z)
    rw [show projection ha hb (rep ha hb z) = z from Quotient.out_eq z] at h
    exact h
  transition _ _ _ hp hq := transition ha hb _ _ _ hp hq

theorem pure : (atlas ha hb).Pure 2 := fun _ ↦ rfl

theorem surface :
    IsComplexManifold (atlas ha hb).object ∧ PureDim (atlas ha hb).object 2 ∧
    CompactSpace (Space ha hb) := by
  let := hausdorff ha hb
  let h : IsOpenQuotientMap (projection ha hb) :=
    ⟨Quotient.mk_surjective,(projection_continuous ha hb),(projection_open ha hb)⟩
  let := h.secondCountableTopology
  exact ⟨(atlas ha hb).manifold,((atlas ha hb).pure_iff).mpr (pure ha hb),compact ha hb⟩

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
