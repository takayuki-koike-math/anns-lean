module

public import ANNS.ChapterIII.MetricPullback

/-! # ANNS III.1.9. From estimates on the entries to vanishing of all first derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 570000

namespace ANNS.ChapterIII.NormalCoordinates

open Complex
open scoped ComplexConjugate Classical

open Matrix ComplexTangent
open scoped Matrix ComplexOrder

open OneOne Wirtinger Asymptotics Filter Set Metric
open scoped Topology ContDiff

variable {n : ℕ} {a : H n → Mat n} {x : H n}

def NormalAtZero (a : H n → Mat n) : Prop :=
  ∀ i j, QuadraticOrder (fun y ↦ a y i j) ((1 : Mat n) i j)

theorem NormalAtZero.value (ha : NormalAtZero a) : a 0 = 1 :=
  Matrix.ext fun i j ↦ (ha i j).jet.1

theorem NormalAtZero.jet_zero (ha : NormalAtZero a) (u v w : H n) : jet a 0 u v w = 0 := by
  simp only [jet_components,D_zero_of_jet (ha _ _).jet.2,zero_mul,Finset.sum_const_zero]

theorem normal_of_jet (ha : Smooth a 0) (hr : RealNear a 0) (he : a 0 = 1)
    (hj : ∀ u v w, jet a 0 u v w = 0) : NormalAtZero a := by
  intro i j
  apply quadratic_of_jet ((ha i j).of_le (by simp)) (by simp [he])
  apply jet_of_D_zero (ha.diff i j)
  · intro u
    rw [← jet_e,hj]
  · intro u
    have h : (fun y ↦ a y i j) =ᶠ[𝓝 (0 : H n)] fun y ↦ conj (a y j i) :=
      hr.mono fun _ hy ↦ (hy.apply i j).symm
    have hh : Db (fun y ↦ a y i j) 0 u = Db (fun y ↦ conj (a y j i)) 0 u := by
      rw [Db,Db,h.fderiv_eq]
    rw [hh,Db_conj (ha.diff j i),← jet_e,hj,map_zero]

theorem normal_jet_iff (ha : Smooth a 0) (hr : RealNear a 0) :
    NormalAtZero a ↔ a 0 = 1 ∧ ∀ u v w, jet a 0 u v w = 0 :=
  ⟨fun h ↦ ⟨h.value,h.jet_zero⟩,fun h ↦ normal_of_jet ha hr h.1 h.2⟩

theorem symmetry_of_normal {F : H n → H n} (ha : Smooth a (F 0))
    (hf : AnalyticAt ℂ F 0) (hj : Function.Surjective (fderiv ℂ F 0))
    (hn : NormalAtZero (pullMetric a F)) : SymmetricJet a (F 0) := by
  intro u v w
  obtain ⟨p,rfl⟩ := hj u
  obtain ⟨q,rfl⟩ := hj v
  obtain ⟨r,rfl⟩ := hj w
  have hp := hn.jet_zero p q r
  have hq := hn.jet_zero q p r
  have h2 := (hf.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) p q
  rw [jet_pull ha hf,h2] at hp
  rw [jet_pull ha hf] at hq
  exact add_right_cancel (hp.trans hq.symm)

end ANNS.ChapterIII.NormalCoordinates
