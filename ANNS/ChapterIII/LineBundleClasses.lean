module

public import ANNS.ChapterIII.BundleClassification
public import ANNS.ChapterIII.BundleGlobalFrame
public import ANNS.ChapterIII.TrivialLineSheaf
public import ANNS.ChapterII.RankDescentLine

/-! # ANNS III.2.12–13 (p.406). Holomorphic line bundles, Picard classes and the Čech comparison. -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

open RankDescent ANNS.ChapterII.Ringed.Descent.Frame
open ANNS.ChapterII.Ringed.InternalHom (space)

namespace Line

open Descent OrderedCech.Comparison

variable (L M : Object A 1)

def picard (A : Atlas X) : BundleClasses A 1 ≃ Pic (space A.functions) :=
  (HolBundle.classification A 1).trans (RankDescent.pic (space A.functions))

def cl : Pic (space A.functions) := lineClass L.sheaf L.rank

theorem picard_apply : picard A (bundleClass L) = cl L := rfl

theorem eq_iff : cl L = cl M ↔ Isomorphic L M :=
  (class_eq_iff L.rank M.rank).trans (isomorphic_iff L M).symm

def trivial (A : Atlas X) : Object A 1 where
  V := Bundle.Trivial X (H 1)
  data := ProductBundle.bundle A 1

theorem zero (A : Atlas X) : cl (trivial A) = 0 :=
  ((class_eq_iff (trivial A).rank (unit_invertible (space A.functions))).mpr
    ⟨ProductBundle.lineIso A⟩).trans (unit_class _)

theorem trivial_iff : L.data.Trivial ↔ cl L = 0 := by
  rw [← zero A,eq_iff]
  rfl

def cech (A : Atlas X) : BundleClasses A 1 ≃ Global (units (space A.functions)) 1 :=
  (picard A).trans (remark_3_104 (space A.functions)).toEquiv

theorem cech_apply :
    cech A (bundleClass L) = L.data.frames.line.atlas.cech :=
  remark_3_104_apply L.rank L.data.frames.line

theorem cech_coordinate (i j : L.data.I) {U : Opens X}
    (h : U ≤ L.data.U i) (k : U ≤ L.data.U j) :
    L.data.frames.line.atlas.g i j h k =
      (L.data.frames.transition.g i j h k).val 0 0 := by
  rw [L.data.frames.transition_g]
  exact (congrArg (fun z ↦ (unitSection (space A.functions) U z).toMul.val)
    (L.data.frames.line.edge_a i j h k)).trans
    (Triv.line_change (L.data.frames.e i) (L.data.frames.e j) h k)

end Line

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
