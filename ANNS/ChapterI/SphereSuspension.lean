module

public import ANNS.ChapterI.MVShift
public import ANNS.ChapterI.MVConnected
public import ANNS.ChapterI.SphereCoverHomology
public import ANNS.ChapterI.PuncturedSpace

/-! # ANNS I.7.17 — homology of spheres from two open caps
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000
open Set Function CategoryTheory Convexity unitInterval
open scoped Simplicial
universe u v

namespace ANNS.Spheres

open ANNS.AlgebraicTopology CategoryTheory.Limits Metric


abbrev Eucl (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Round (n : ℕ) := ↥(sphere (0 : Eucl (n+1)) 1)
abbrev H (n q : ℕ) := IntegralSingularHomology (Round n) q
abbrev Z := ModuleCat.of ℤ (ULift.{0} ℤ)

open ContinuousMap

theorem path_of_homotopy {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) [PathConnectedSpace Y] : PathConnectedSpace X := by
  have h (x : X) : Joined (e.invFun (e.toFun x)) x := ⟨e.left_inv.some.evalAt x⟩
  exact ⟨Nonempty.map e.invFun inferInstance,fun x y ↦
    (h x).symm.trans (((PathConnectedSpace.joined _ _).map e.invFun.continuous).trans (h y))⟩

theorem unit_path (n : ℕ) (hn : n ≠ 0) : PathConnectedSpace (Round n) := by
  apply isPathConnected_iff_pathConnectedSpace.mp
  apply isPathConnected_sphere _ _ zero_le_one
  rw [← Module.finrank_eq_rank,finrank_euclideanSpace_fin]
  exact_mod_cast (show 1 < n+1 by omega)

def degreeZero (n : ℕ) (hn : n ≠ 0) : H n 0 ≅ Z :=
  let : PathConnectedSpace (Round n) := unit_path n hn
  integralSingularHomologyZeroIso _

theorem higher_one_zero (n : ℕ) (hn : n ≠ 0) : IsZero (H (n+1) 1) := by
  let : PathConnectedSpace (Round n) := unit_path n hn
  let : PathConnectedSpace ↥(upperCap (n+1) ∩ lowerCap (n+1)) :=
    path_of_homotopy (euclidean_beltHomotopyEquiv (n+1))
  obtain ⟨hu,hv,hc⟩ := euclidean_open_cover (n+1)
  obtain ⟨h,k⟩ := euclidean_caps_contractible (n+1)
  exact MayerVietoris.one_zero _ _ _ hu hv hc

def suspension (n q : ℕ) (hq : q ≠ 0) :
    H n (q+1) ≅ IntegralSingularHomology ↥(sphere (0 : Eucl n) 1) q := by
  obtain ⟨hu,hv,hc⟩ := euclidean_open_cover n
  obtain ⟨h,k⟩ := euclidean_caps_contractible n
  exact MayerVietoris.shift _ _ _ hu hv hc q hq ≪≫ beltHomologyIso n q

end ANNS.Spheres
