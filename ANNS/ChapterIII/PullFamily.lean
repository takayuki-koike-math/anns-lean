module

public import ANNS.ChapterIII.PrincipalMap

/-! # ANNS III.2.64. Open pullback of local holomorphic equations and zero sets -/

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

namespace Principal

open AnalyticGeometry.Codimension LocalEquation Along Dimension
open scoped ENat

variable {F G : Family R}

open Fractions
open scoped nonZeroDivisors

def pullFamily (i : R ⟶ T) (H : Family T) : Family R where
  germ p := localMap i p (H.germ (i.val.base p))
  local_eq x := by
    obtain ⟨V,hx,f,hf⟩ := H.local_eq (i.val.base x)
    refine ⟨(Opens.map i.val.base).obj V,hx,i.val.c.app (op V) f,fun p ↦ ?_⟩
    have he : localMap i p.val (germAt T (U := V) (x := i.val.base p.val) p.property f) =
        germAt R p.property (i.val.c.app (op V) f) :=
      PresheafedSpace.stalkMap_germ_apply i.val.toHom V p.val p.property f
    rw [← he]
    exact (hf ⟨i.val.base p.val,p.property⟩).map (localMap i p.val)

theorem pull_zeros (i : R ⟶ T) (H : Family T) :
    zeros (pullFamily i H) = i.val.base ⁻¹' zeros H := by
  ext p
  change ¬ IsUnit (localMap i p _) ↔ ¬ IsUnit _
  exact not_congr (isUnit_map_iff (localMap i p) _)

variable (i : R ⟶ T) [LocallyRingedSpace.IsOpenImmersion i.val]

theorem pull_ne {H : Family T} (hn : NonvanishingGerms H) :
    NonvanishingGerms (pullFamily i H) := fun x ↦
  (map_ne_zero_iff (openStalk i x) (openStalk i x).injective).mpr (hn _)

theorem pull_germ (H : Family T) (p : R.space) :
    (pullFamily i H).germ p = openStalk i p (H.germ (i.val.base p)) := rfl

theorem emult_transport {S B : Type} [CommRing S] [CommRing B] (e : S ≃+* B) (a b : S) :
    emultiplicity (e a) (e b) = emultiplicity a b := by
  have h := VanishingOrder.order_equiv e (Ideal.span {a}) b
  rw [Ideal.map_span,Set.image_singleton,order_principal,order_principal] at h
  exact h

end Principal

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
