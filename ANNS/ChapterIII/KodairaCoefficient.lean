module

public import ANNS.ChapterIII.KodairaCoordinateIdeal

/-! # ANNS III.2.136. Simultaneous interpolation of coordinates modulo a defining ideal -/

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


open HolBundle.Presentation HolBundle.Presentation.Hodge ANNS.ChapterII.Ringed.BundleSections
open ComplexTangent Bundle Atlas DefiningIdeal
open scoped CousinData.Vector Bundle
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {r n m : ℕ} {U V T : Opens X}
    {x : X} {ι : Type} (L : HolBundle.Object A r) (J : DefiningIdeal A.object)


open QuotientCoherence (germAt germAt_res)

def coefficient (e : L.data.Frame T) (hx : x ∈ T) (t : sec L.sheaf ⊤) (j : Fin r) :
    LocalRing A.object x :=
  germAt A.object hx (readSection L e le_rfl (resM le_top t) j)


theorem coordinate_congr (e : L.data.Frame T) (k : U ≤ T) (hx : x ∈ U)
    (t : sec L.sheaf ⊤) (w : sec L.sheaf U) (u : sec (J.tensorWith L.sheaf) U)
    (hu : (J.multiply L.sheaf).val.app (op U) u = resM le_top t - w) (j : Fin r) :
    coefficient L e (k hx) t j - germAt A.object hx (readSection L e k w j) ∈ J.atPoint x := by
  have h := ideal_on_tensor L J e k u j
  change Nadel.contractHol J L.data U u = _ at hu
  rw [hu] at h
  unfold readSection at h
  rw [map_sub,Pi.sub_apply] at h
  have ha : coefficient L e (k hx) t j = germAt A.object hx
      (readSection L e k (resM le_top t) j) := by
    unfold coefficient
    rw [← germAt_res (R := A.object) k hx]
    change germAt A.object hx (readSection L e k (resM k (resM le_top t)) j) = _
    rw [res_comp]
  rw [ha,← map_sub]
  exact J.germ_mem hx h
end KodairaEmbedding

end ANNS.ChapterIII.ComplexGeometry
