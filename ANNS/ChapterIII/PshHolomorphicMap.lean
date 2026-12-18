module

public import ANNS.ChapterIII.PshDefinition

/-! # ANNS III.2.87. Pullback on non-reduced spaces by the actual morphism of locally ringed spaces. No disk criterion is used. -/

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

namespace Potentials

open Reduction Plurisubharmonic Plurisubharmonic.Space Oka.Stein

variable {E : Type} {h : IsComplexSpace R} {ht : IsComplexSpace T}
    {φ : R ⟶ T} {u : R.space → WithBot ℝ} {g : R.space → ℝ} {l : ℕ∞ω}

variable {D' : Set T.space} {v : T.space → WithBot ℝ}

theorem lift_morphism (h : IsComplexSpace R) (ht : IsComplexSpace T)
    (φ : R ⟶ T) (x : R.space) :
    HasLifts (base h) (base ht) φ.val.base x :=
  hasLifts (ThickModel.reducedMap h ht φ) x

theorem pull_at (h : IsComplexSpace R) {P : Condition E} (hp : Stable P)
    (φ : R ⟶ T) {w : T.space → E} (hw : Extends (base ht) P w (φ.val.base x)) :
    Extends (base h) P (w ∘ φ.val.base) x :=
  hw.pull hp (lift_morphism h ht φ x) (patch_exists h x).some

theorem pull (h : IsComplexSpace R) {P : Condition E} (hp : Stable P)
    (φ : R ⟶ T) {w : T.space → E} (hw : HasOn (base ht) P w D')
    (hm : MapsTo φ.val.base A D') : HasOn (base h) P (w ∘ φ.val.base) A :=
  fun _ hx ↦ pull_at h hp φ (hw _ (hm hx))

theorem pull_psh (h : IsComplexSpace R) (φ : R ⟶ T)
    (hv : PshOn (base ht) v D') (hm : MapsTo φ.val.base A D') :
    PshOn (base h) (v ∘ φ.val.base) A := pull h stable_ps φ hv hm

theorem pull_joint (h : IsComplexSpace R) (φ : R ⟶ T)
    {w : T.space → ℝ} (hw : CkPshOn (base ht) l w D') (hm : MapsTo φ.val.base A D') :
    CkPshOn (base h) l (w ∘ φ.val.base) A :=
  pull h (stable_joint _ stable_ps) φ hw hm

end Potentials

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
