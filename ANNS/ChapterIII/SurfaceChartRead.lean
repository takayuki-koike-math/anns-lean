module

public import ANNS.ChapterIII.SurfaceChartParameters

/-! # ANNS III.2.71–72. Reading a pulled coordinate on an arbitrary centred chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {C R T S L : LocRingSpC}
open Modification LocalCoordinates
open Cartier Cartier.Pullback LocalEquation Fractions
open QuotientCoherence (germAt)
open scoped nonZeroDivisors
open IsLocalRing ANNS.ChapterIII.ComplexTangent PointBlowup
open scoped ENat LinearAlgebra.Projectivization
open PointPrincipal
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {M : Atlas X} {N : Atlas Y} {p : X} {q : Y} {n m k : ℕ}

def window (c : Center M p n) : Opens X := ⟨c.e.source,c.e.open_source⟩

def sectionCoord (c : Center M p n) (i : Fin (n+1)) : M.Ring (window c) :=
  M.ofGood (window c) (fun x => c.e x i) (fun _ h => Atlas.good_pi.mp (c.good h) i)

theorem represent (c : Center M p n) (i : Fin (n+1)) :
    coordinate c i = germAt M.object (show p ∈ window c from c.mem) (sectionCoord c i) := by
  apply chart_injective c
  rw [coordinate_value,TestMap.probe_germ (D := window c) _ c.mem (sectionCoord c i)]
  apply Subtype.ext
  apply Germ.coe_eq.mpr
  filter_upwards [(chartProbe c).near (D := window c) c.mem,
    c.e.open_target.eventually_mem c.target] with z hz ht
  exact (congrFun (c.e.right_inv ht) i).symm.trans
    ((chartProbe c).at_value (sectionCoord c i) hz).symm

theorem read (u : N.object ⟶ M.object) (d : Center N q k)
    (c : Center M (u.val.base q) n) (i : Fin (n+1)) :
    ((chartProbe d).probe (sharp u q (coordinate c i))).val =
      (↑(fun z : H (k+1) => c.e (u.val.base (d.e.symm z)) i) : Germ (𝓝 (0 : H (k+1))) ℂ) := by
  let U : Opens Y := pre u (window c)
  have hq : q ∈ U := c.mem
  let a : N.Ring U := u.val.c.app (op (window c)) (sectionCoord c i)
  have ha : sharp u q (coordinate c i) = germAt N.object hq a := by
    rw [represent]
    exact PresheafedSpace.stalkMap_germ_apply u.val.toHom (window c) q hq (sectionCoord c i)
  rw [ha,TestMap.probe_germ _ hq a]
  apply Germ.coe_eq.mpr
  filter_upwards [(chartProbe d).near hq] with z hz
  exact ((chartProbe d).at_value a hz).trans
    (Atlas.pullback u (window c) (sectionCoord c i) ⟨_,hz⟩)

theorem read_scalar (d : Center N q k) (a : ℂ) :
    ((chartProbe d).probe (LocalCoordinates.scalar N.object q a)).val =
      (↑(fun _ : H (k+1) => a) : Germ (𝓝 (0 : H (k+1))) ℂ) := by
  let r : N.Ring ⊤ := N.object.scalar a
  change ((chartProbe d).probe (germAt N.object (U := ⊤) trivial r)).val = _
  rw [TestMap.probe_germ (D := ⊤) _ trivial r]
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun z => (chartProbe d).at_value r (v := z) trivial

theorem residues (u : T ⟶ R) (z : T.space) (b : LocalRing T z) :
    ∃ a, b - sharp u z a ∈ maximalIdeal (LocalRing T z) := by
  refine ⟨LocalCoordinates.scalar R _ (T.germValue z b),?_⟩
  rw [show sharp u z = localMap u z from rfl,local_scalar]
  exact remove_constant T z b

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.SurfaceDescent
