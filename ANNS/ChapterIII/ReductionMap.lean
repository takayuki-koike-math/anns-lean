module

public import ANNS.ChapterIII.ReductionSpace

/-! # ANNS III.2.38. Reduction of morphisms and its universal property -/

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

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Reduction

open DefiningIdeal

theorem kills (h : Reduced T) (f : T ⟶ R) : (nil R).Vanishes f := by
  rw [vanishes_stalk]
  intro p z hz
  have : IsReduced (LocalRing T p) := h p
  have e := ((mem_nil _).mp hz).map (f.val.stalkMap p).hom
  exact (isNilpotent_iff_eq_zero.mp e)

theorem universal (h : Reduced T) (f : T ⟶ R) :
    ∃! g : T ⟶ object R, g ≫ inclusion R = f :=
  ((nil R).universal f).mp (kills h f)

def descend (h : Reduced T) (f : T ⟶ R) : T ⟶ object R :=
  (nil R).lift f (kills h f)

theorem descend_comp (h : Reduced T) (f : T ⟶ R) :
    descend h f ≫ inclusion R = f := (nil R).lift_comp _ _

def map (f : R ⟶ T) : object R ⟶ object T :=
  descend (reduced R) (inclusion R ≫ f)

theorem map_comp (f : R ⟶ T) : map f ≫ inclusion T = inclusion R ≫ f :=
  descend_comp _ _

theorem map_base (f : R ⟶ T) (p : (object R).space) :
    topology T ((map f).val.base p) = f.val.base (topology R p) :=
  (nil T).lift_base (inclusion R ≫ f) (kills (reduced R) _) p

def functor : LocRingSpC ⥤ LocRingSpC where
  obj := object
  map := map
  map_id R := by
    apply (cancel_mono (inclusion R)).mp
    rw [map_comp,Category.id_comp,Category.comp_id]
  map_comp {R T S} f g := by
    apply (cancel_mono (inclusion S)).mp
    rw [map_comp,Category.assoc,map_comp,← Category.assoc (map f),map_comp,Category.assoc]

def counit : functor ⟶ 𝟭 LocRingSpC where
  app := inclusion
  naturality _ _ f := map_comp f

def fixed (h : Reduced R) : object R ≅ R where
  hom := inclusion R
  inv := descend h (𝟙 R)
  hom_inv_id := by
    apply (cancel_mono (inclusion R)).mp
    rw [Category.assoc,descend_comp,Category.comp_id,Category.id_comp]
  inv_hom_id := descend_comp _ _

def idempotent (R : LocRingSpC) : object (object R) ≅ object R := fixed (reduced R)

end Reduction

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
