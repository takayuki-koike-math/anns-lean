module

public import ANNS.ChapterIII.ReducedPull
public import ANNS.ChapterIII.CanonicalThickening
public import Oka.ThickMap

/-! # ANNS III.2.169. The ring morphism of II.3.99 and its compatibility square over reduction -/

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

namespace ThickModel

open Reduction Oka Oka.Stein

open Oka.Transfer (pre pull)

variable (h : IsComplexSpace R) (kT : IsComplexSpace T) (f : R ⟶ T)

abbrev ringed (f : R ⟶ T) : R.space.toRingedSpace ⟶ T.space.toRingedSpace :=
  InducedCategory.homMk f.val.toHom

def lift : Oka.Grauert.Layers.Lift (thickening h) (thickening kT) (reducedMap h kT f) where
  σ := Modules.mapRing (ringed f)
  square := by
    intro V a
    apply (functions h).ext
    intro x
    refine (value_eq (R := R) (U := pre f.val.base V) x (f.val.c.app (op V) a) h).trans ?_
    refine (LocRingSpC.remark_3_95 f (V := V) x a).trans ?_
    exact ((value_eq (R := T) (U := V) ⟨f.val.base x.val,x.property⟩ a kT).symm.trans
      ((reducedMap h kT f).ev _ x).symm)

theorem direct_eq :
    Oka.Transfer.direct (lift h kT f).σ = Modules.direct (ringed f) := rfl

end ThickModel

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
