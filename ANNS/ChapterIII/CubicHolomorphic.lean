module

public import ANNS.ChapterIII.CubicEquation

/-! # ANNS III.2.47. Holomorphic equation and parametrization in projective charts -/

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
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

open ANNS.Projective Atlas ProjectiveAtlas
open scoped LinearAlgebra.Projectivization

namespace NodalCubic

open Tautological

abbrev basis (n : ℕ) := ContinuousLinearEquiv.refl ℂ (H (n+1))

theorem coord (i : Fin n) (v : H n) : AnalyticAt ℂ (fun z : H n ↦ z i) v :=
  (ContinuousLinearMap.proj i : H n →L[ℂ] ℂ).analyticAt v

theorem cubic_analytic (v : H 3) : AnalyticAt ℂ cubic v :=
  (((coord 1 v).pow 2).mul (coord 2 v)).sub
    (((coord 0 v).pow 2).mul ((coord 0 v).add (coord 2 v)))

theorem homogeneous_analytic (v : H 2) : AnalyticAt ℂ homogeneous v := by
  have e := ((coord 0 v).pow 2).sub ((coord 1 v).pow 2)
  apply (analyticAt_pi_iff (f := fun i z ↦ homogeneous z i)).mpr
  intro i
  fin_cases i
  · exact (coord 1 v).mul e
  · exact (coord 0 v).mul e
  · exact (coord 1 v).pow 3

theorem analytic : (standard 2).AnalyticSubset curve := by
  intro p
  obtain ⟨e,he⟩ := (coordinates (basis 2)).cover p
  refine ⟨window e,he,1,fun _ ↦ ofGood (standard 2) (window e)
      (cubic ∘ normalized (lead e)) (fun _ h ↦
        (good_normalized (basis 2) e h).postcomp (cubic_analytic _)),?_⟩
  intro q
  simp only [Fin.forall_fin_one]
  change q.val ∈ curve ↔ cubic (normalized (lead e) q.val) = 0
  exact (congrArg (· ∈ curve) (mk_normalized _ _ q.property)).symm.to_iff.trans (mem_mk _)

theorem nu_regular : (standard 1).Regular (standard 2) nu := by
  intro p
  obtain ⟨e,he⟩ := (coordinates (basis 1)).cover p
  refine mk_regular (basis 2)
    ((good_normalized (basis 1) e he).postcomp (homogeneous_analytic _))
    (nonzero (normalized_ne_zero _ _ he)) ?_
  filter_upwards [(window e).isOpen.eventually_mem he] with q hq
  have h := normalized_ne_zero _ _ hq
  have H := nu_mk h
  rw [mk_normalized _ _ hq] at H
  rw [H]
  exact mem_line _ _

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
