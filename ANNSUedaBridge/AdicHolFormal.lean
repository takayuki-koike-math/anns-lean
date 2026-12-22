module

public import ANNSUedaBridge.AdicHolGerm
public import ANNSUedaBridge.AdicStalkDescent

/-! # ANNS IV.2.20–24. The colimit of formal series on neighborhoods and the map to series of germs -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite
open scoped Classical
namespace CommonDomain
open ANNS.HolomorphicGerm
variable {U V W : Opens ℂ} {c : ℂ}

open FormalPrinciple.Change

def formal : (TopCat.of ℂ).Presheaf CommRingCat.{0} where
  obj U := CommRingCat.of (PowerSeries (Hol U.unop))
  map i := CommRingCat.ofHom (PowerSeries.map (restrict i.unop.le))
  map_id _ := rfl
  map_comp _ _ := rfl

def evaluation (c : ℂ) : Evaluation formal c (PowerSeries (O c)) where
  read _ h := PowerSeries.map (toGerm h)
  comp := by
    intro U V i h a
    apply PowerSeries.ext
    intro n
    change PowerSeries.coeff n (PowerSeries.map (toGerm h)
      (PowerSeries.map (restrict i.le) a)) =
      PowerSeries.coeff n (PowerSeries.map (toGerm (i.le h)) a)
    rw [PowerSeries.coeff_map,PowerSeries.coeff_map,PowerSeries.coeff_map,germ_restrict]

/-- The canonical map colim (O(U)[[w]]) → O_c[[w]]. -/
def compare (c : ℂ) : formal.stalk c →+* PowerSeries (O c) := (evaluation c).hom

theorem compare_germ (h : c ∈ U) (s : PowerSeries (Hol U)) :
    compare c (formal.germ U c h s) = PowerSeries.map (toGerm h) s :=
  (evaluation c).formula h s

end CommonDomain
end
end ANNS.ChapterIV.JetTopology
