module

public import ANNSUedaBridge.FormalAdicRecover

/-! # ANNS IV.2.18. The intrinsic completion map is invertible on sections over every open -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

namespace Recompletion
variable {W : Opens J.base}

/-- The canonical completion map written on ambient opens. -/
def again (J : DefiningIdeal R) (W : Opens J.base) : Model.Sec J W →+* Twice J W :=
  Model.restrictAnalytic (rad J) (rad J).support W

theorem again_at (s : Model.Sec J W) (q : W) :
    atPoint (again J W s) q = Tower.of (vanishingIdeal J q.val)
      ((Model.presheaf J J.support).germ W q.val q.property s) := rfl

theorem point_ext {s t : Twice J W} (e : ∀ q : W, atPoint s q = atPoint t q) : s = t :=
  Subtype.ext (funext fun q => e ⟨q.val.val,q.property⟩)

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

theorem recover_again (s : Model.Sec J W) :
    recover h hj (again J W s) = s := by
  apply Subtype.ext
  funext q
  change flatten h hj q.val (atPoint (again J W s) q) = _
  rw [again_at,flatten_of,Model.value_germ]

theorem again_recover (s : Twice J W) :
    again J W (recover h hj s) = s := by
  apply point_ext
  intro q
  apply flatten_injective h hj
  rw [again_at,flatten_of,Model.value_germ]
  rfl

theorem bijective (W : Opens J.base) : Bijective (again J W) :=
  ⟨LeftInverse.injective (recover_again h hj), RightInverse.surjective (again_recover h hj)⟩

def equiv (W : Opens J.base) : Model.Sec J W ≃+* Twice J W :=
  RingEquiv.ofBijective _ (bijective h hj W)

end Recompletion

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
