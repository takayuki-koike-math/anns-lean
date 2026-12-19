module

public import ANNS.ChapterIII.SectionMatrices
public import ANNS.ChapterIII.ConstantCoefficients

/-! # ANNS III.2.123. Unitary transition matrices in the structure sheaf, including nilpotent coefficients -/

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

namespace SpaceBundle

open RankDescent Descent Descent.Frame Bundle Matrix
open scoped CousinData.Vector Bundle

variable {X : LocRingSpC} {D E : Opens X.space} {r : ℕ}

namespace Flat
variable {M : Modules.Mod X.space.toRingedSpace}
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5200
set_option maxHeartbeats 1920000

abbrev constant (X : LocRingSpC) (D : Opens X.space) :=
  ANNS.ChapterII.Ringed.constants X.space X.scalar D

theorem eval_constant (x : D) (z : ℂ) : X.value x (constant X D z) = z :=
  X.value_const x z

/-- The matrix on a neighbourhood must be constant in O_X. Merely testing
its values on the underlying topological space can lose nilpotent terms. -/
def OnOverlap (X : LocRingSpC) {D : Opens X.space} (g : Mat X r D) : Prop :=
  ∀ x : D, ∃ (V : Opens X.space) (_ : x.val ∈ V) (k : V ≤ D)
      (u : unitaryGroup (Fin r) ℂ),
    ∀ i j, (resGL k g).val i j = constant X V (u.val i j)

def Compatible (X : LocRingSpC) {M : Modules.Mod X.space.toRingedSpace}
    (e : Frames M r) : Prop :=
  ∀ i j, OnOverlap X (e.transition.matrix i j)

structure Structure (X : LocRingSpC) (M : Modules.Mod X.space.toRingedSpace) (r : ℕ) where
  positive : 0 < r
  frames : Frames M r
  compatible : Compatible X frames

def definition_2_123 (X : LocRingSpC) (M : Modules.Mod X.space.toRingedSpace) (r : ℕ) : Prop :=
  Nonempty (Structure X M r)

theorem rank (h : definition_2_123 X M r) : Modules.Rank M r :=
  h.some.frames.rank

theorem positive (h : definition_2_123 X M r) : 0 < r :=
  h.some.positive

end Flat

end SpaceBundle

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
