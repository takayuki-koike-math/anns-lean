module

public import ANNS.ChapterIII.CubicAffine
public import ANNS.ChapterIII.CubicHolomorphic

/-! # ANNS III.2.47. Off the node the inverse is the homogeneous ratio [Y : X] -/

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

def swapXY (v : H 3) : H 2 := ![v 1,v 0]

def inverse (p : P 2) : P 1 :=
  if h : swapXY p.rep ≠ 0 then Projectivization.mk ℂ _ h else param 1

theorem inverse_mk {v : H 3} (hv : v ≠ 0) (hw : swapXY v ≠ 0) :
    inverse (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (swapXY v) hw := by
  obtain ⟨a,ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have hh : swapXY (Projectivization.mk ℂ v hv).rep = a.val • swapXY v := by
    rw [← ha,Units.smul_def]
    funext i
    fin_cases i <;> rfl
  have hn : swapXY (Projectivization.mk ℂ v hv).rep ≠ 0 := by
    rw [hh]
    exact smul_ne_zero a.ne_zero hw
  rw [inverse,dite_eq_left hn]
  exact (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr ⟨a.val,hh.symm⟩

theorem swap_ne {v : H 3} (hv : v ≠ 0)
    (h : Projectivization.mk ℂ v hv ≠ node) : swapXY v ≠ 0 := by
  intro he
  have hx : v 0 = 0 := congrFun he 1
  have hy : v 1 = 0 := congrFun he 0
  apply h
  rw [node,plane_mk]
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨v 2,by funext i; fin_cases i <;> simp [hx,hy]⟩

theorem inverse_regular {p : P 2} (hp : p ≠ node) :
    (standard 2).RegularAt (standard 1) inverse p := by
  obtain ⟨e,he⟩ := (Tautological.coordinates (basis 2)).cover p
  have ha (v : H 3) : AnalyticAt ℂ swapXY v := by
    apply (analyticAt_pi_iff (f := fun i z ↦ swapXY z i)).mpr
    intro i
    fin_cases i
    · exact coord 1 v
    · exact coord 0 v
  have hn := normalized_ne_zero _ _ he
  have hg := (Tautological.good_normalized (basis 2) e he).postcomp (ha _)
  have hw := swap_ne hn (by rwa [mk_normalized _ _ he])
  refine Tautological.mk_regular (basis 1) hg hw ?_
  filter_upwards [(Tautological.window e).isOpen.eventually_mem he,
    hg.continuousAt.eventually_ne hw] with q hq h
  have H := inverse_mk (normalized_ne_zero _ _ hq) h
  rw [mk_normalized _ _ hq] at H
  rw [H]
  exact Tautological.mem_line _ _

end NodalCubic

end ANNS.ChapterIII.ComplexGeometry
