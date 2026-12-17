module

public import ANNS.ChapterIII.LineBundleClasses
public import ANNS.ChapterIII.TensorSheaf

/-! # ANNS p.406 follows III.2.13. Picard operations are the actual tensor, dual and powers. -/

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

abbrev dual : Object A 1 := Presentation.Dual.bundle L.data

abbrev tensor : Object A 1 := Presentation.Tensor.bundle L.data M.data

theorem dual_class : cl (dual L) = -cl L :=
  ((class_eq_iff (dual L).rank (dual_rank L.rank)).mpr
    ⟨Presentation.Dual.iso L.data⟩).trans (RankDescent.dual_class L.rank)

theorem tensor_class : cl (tensor L M) = cl L + cl M :=
  ((class_eq_iff (tensor L M).rank (Framing.invertible_tensor L.rank M.rank)).mpr
    ⟨(Presentation.Tensor.iso L.data M.data).symm⟩).trans
    (Framing.remark_3_104_tensor L.rank M.rank)

theorem inverse : (tensor L (dual L)).data.Trivial := by
  rw [trivial_iff,tensor_class,dual_class,add_neg_cancel]

def power : ℕ → Object A 1
  | 0 => trivial A
  | n+1 => tensor (power n) L

theorem power_class (k : ℕ) : cl (power L k) = k • cl L := by
  induction k with
  | zero => rw [power,zero,zero_smul]
  | succ k ih => rw [power,tensor_class,ih,succ_nsmul]

def zpower : ℤ → Object A 1
  | .ofNat n => power L n
  | .negSucc n => power (dual L) (n+1)

theorem zpower_class (k : ℤ) : cl (zpower L k) = k • cl L := by
  cases k with
  | ofNat n => simp [zpower,power_class]
  | negSucc n =>
    rw [zpower,power_class,dual_class,smul_neg,
      show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) by omega,neg_smul,natCast_zsmul]

theorem zpower_add (j k : ℤ) :
    Isomorphic (zpower L (j+k)) (tensor (zpower L j) (zpower L k)) := by
  rw [← eq_iff,tensor_class,zpower_class,zpower_class,zpower_class,add_smul]

theorem zpower_neg (k : ℤ) : Isomorphic (zpower L (-k)) (dual (zpower L k)) := by
  rw [← eq_iff,dual_class,zpower_class,zpower_class,neg_smul]

end Line

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
