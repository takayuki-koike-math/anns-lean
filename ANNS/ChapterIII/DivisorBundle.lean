module

public import ANNS.ChapterIII.DivisorPicard
public import ANNS.ChapterIII.LineBundleOperations

/-! # ANNS III.2.65. The holomorphic line bundle of a divisor, constructed by III.2.12 with the given frames -/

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

namespace Cartier

open LocalEquation Fractions
open scoped nonZeroDivisors

namespace Twist

variable {D E : Divisor R} {f g : (M R U)ˣ} {s t : M R U}

open HolBundle Descent

variable {X : Type} [TopologicalSpace X] {A : ComplexGeometry.Atlas X}

def bundle (A : ComplexGeometry.Atlas X) (D : Divisor A.object) : Object A 1 :=
  Gluing.ofFrames (frames D)

variable (J K : Divisor A.object)

def sectionIso : sheaf J ≅ (bundle A J).sheaf := Gluing.recover (frames J)

theorem bundle_class : HolBundle.Line.cl (bundle A J) = pic J :=
  (class_eq_iff (bundle A J).rank (rank J)).mpr ⟨(sectionIso J).symm⟩

theorem tensor_bundle : Isomorphic (bundle A (J*K))
    (HolBundle.Line.tensor (bundle A J) (bundle A K)) := by
  rw [← HolBundle.Line.eq_iff,HolBundle.Line.tensor_class,bundle_class,bundle_class,
    bundle_class,pic_mul]

theorem dual_bundle : Isomorphic (bundle A J⁻¹) (HolBundle.Line.dual (bundle A J)) := by
  rw [← HolBundle.Line.eq_iff,HolBundle.Line.dual_class,bundle_class,bundle_class,pic_inv]

theorem trivial_bundle : Isomorphic (bundle A (1 : Divisor A.object))
    (HolBundle.Line.trivial A) := by
  rw [← HolBundle.Line.eq_iff,HolBundle.Line.zero,bundle_class,pic_one]


end Twist

end Cartier

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
