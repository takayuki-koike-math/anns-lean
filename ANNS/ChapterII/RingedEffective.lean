module

public import ANNS.ChapterII.RingedTuples

/-! # II.3.104. Local trivializations of the glued module -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed


namespace Descent
open OrderedCech OrderedCech.Comparison
attribute [local instance] has_ext
universe u
variable {X : RingedSpace.{u}}

open Modules
variable {M : Modules.Mod X} {U V W T D : Opens X}
variable {N : Modules.Mod X} {ι : Type u} {P : ι → Opens X}

open Descent.Frame

namespace Atlas
variable (A : Atlas X)

def read (i : A.I) (h : T ≤ A.U i) (x : A.tuples T) : R X T :=
  resR (le_inf le_rfl h) (x.val i)

def write (i : A.I) (h : T ≤ A.U i) (a : R X T) : A.tuples T :=
  ⟨fun j ↦ A.g j i inf_le_right (inf_le_left.trans h) * resR inf_le_left a, by
    intro j k D d hj hk
    rw [map_mul,map_mul,compR,compR,g_res,g_res,←mul_assoc,g_mul]⟩

theorem read_write (i j : A.I) (hi : T ≤ A.U i) (hj : T ≤ A.U j) (a : R X T) :
    A.read i hi (A.write j hj a) = A.g i j hi hj * a := by
  unfold read write
  dsimp only
  rw [map_mul,g_res,compR,idR]

theorem write_read (i : A.I) (h : T ≤ A.U i) (x : A.tuples T) :
    A.write i h (A.read i h x) = x := by
  apply Subtype.ext
  funext j
  unfold read write
  dsimp only
  rw [compR]
  exact (x.property j i (T ⊓ A.U j) inf_le_left inf_le_right (inf_le_left.trans h)).symm.trans
    (idR _)

def chart (i : A.I) (h : T ≤ A.U i) : A.tuples T ≃ₗ[R X T] R X T where
  toFun := A.read i h
  invFun := A.write i h
  left_inv := A.write_read i h
  right_inv a := by rw [A.read_write,A.g_id,one_mul]
  map_add' x y := map_add (resR (le_inf le_rfl h)) (x.val i) (y.val i)
  map_smul' a x := by
    change resR (le_inf le_rfl h) (resR inf_le_left a * x.val i) =
      a * resR (le_inf le_rfl h) (x.val i)
    rw [map_mul,compR,idR]

theorem chart_natural (i : A.I) (h : T ≤ A.U i) (k : D ≤ T) (x : A.tuples T) :
    A.read i (k.trans h) (A.restrict k x) = resR k (A.read i h x) := by
  change resR (le_inf le_rfl (k.trans h)) (resR (inf_le_inf k le_rfl) (x.val i)) =
    resR k (resR (le_inf le_rfl h) (x.val i))
  rw [compR,compR]

def basis (i : A.I) : Frame A.moduleSheaf (A.U i) := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V ↦ (A.chart i V.unop.hom.le).toModuleIso) ?_)
  intro B D f
  ext x
  exact A.chart_natural i B.unop.hom.le f.unop.left.le x

def framed : Framing A.moduleSheaf := ⟨A.I,A.U,A.total,A.basis⟩

theorem invertible : Modules.Invertible A.moduleSheaf := Framing.frames_iff.mp ⟨A.framed⟩

theorem coeff_g (i j : A.I) (hi : T ≤ A.U i) (hj : T ≤ A.U j) :
    coeff (A.basis i) (A.basis j) hi hj = A.g i j hi hj :=
  (A.read_write i j hi hj 1).trans (mul_one _)

end Atlas
end Descent
end ANNS.ChapterII.Ringed
