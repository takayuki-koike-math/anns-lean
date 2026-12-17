module

public import ANNS.ChapterIII.TautologicalBundle
public import ANNS.ChapterIII.LinePicard

/-! # ANNS III.2.18. The integer twists on projective space in the line convention. -/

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

open ANNS.Projective Atlas ProjectiveAtlas HolBundle
open scoped LinearAlgebra.Projectivization

namespace Tautological

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (b : E ≃L[ℂ] H (n+1))

open HolBundle.Line
set_option maxRecDepth 4096

/-- O(m) uses the *negative* m-th power of the tautological bundle. -/
abbrev twist (m : ℤ) : Object (atlas b) 1 := zpower (bundle b) (-m)

abbrev O (m : ℤ) := (twist b m).sheaf

theorem twist_nonneg (k : ℕ) :
    twist b k = power (dual (bundle b)) k := by
  cases k with
  | zero => rfl
  | succ k => rfl

theorem twist_nonpos (k : ℕ) : twist b (-(k : ℤ)) = power (bundle b) k := by
  rw [twist,neg_neg]
  rfl

def twistZero : O b 0 ≅ InternalHom.scalars (InternalHom.space (atlas b).functions) :=
  ProductBundle.lineIso (atlas b)

theorem twist_class (m : ℤ) : cl (twist b m) = (-m) • cl (bundle b) :=
  zpower_class _ _

theorem twist_sum (j k : ℤ) :
    Isomorphic (twist b (j+k)) (tensor (twist b j) (twist b k)) := by
  rw [twist,neg_add]
  exact zpower_add _ _ _

theorem twist_dual (k : ℤ) :
    Isomorphic (twist b (-k)) (dual (twist b k)) :=
  zpower_neg _ _

theorem twist_minusOne : Isomorphic (twist b (-1)) (bundle b) := by
  rw [← eq_iff,twist_class,neg_neg,one_smul]

theorem twist_one : Isomorphic (twist b 1) (dual (bundle b)) := by
  rw [← eq_iff,twist_class,dual_class,neg_one_smul]

def sheafSum (j k : ℤ) :
    O b (j+k) ≅ (Modules.tensor (O b k)).obj (O b j) :=
  Classical.choice ((isomorphic_iff _ _).mp (twist_sum b j k)) ≪≫
    (Presentation.Tensor.iso (twist b j).data (twist b k).data).symm

def sheafDual (m : ℤ) : O b (-m) ≅ InternalHom.dual (O b m) :=
  Classical.choice ((isomorphic_iff _ _).mp (twist_dual b m)) ≪≫
    Presentation.Dual.iso (twist b m).data

def sheafMinusOne : O b (-1) ≅ minusOne b :=
  Classical.choice ((isomorphic_iff _ _).mp (twist_minusOne b))

def sheafOne : O b 1 ≅ InternalHom.dual (minusOne b) :=
  Classical.choice ((isomorphic_iff _ _).mp (twist_one b)) ≪≫
    Presentation.Dual.iso (bundle b).data

end Tautological


end ANNS.ChapterIII.ComplexGeometry
