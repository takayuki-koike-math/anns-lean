module

public import Oka.SteinDual

/-! The split square-zero algebra of a module on a possibly nonreduced space, defined on each open set. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SplitExtension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {X : Type} [TopologicalSpace X]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)} {A : Functions X}
variable (T : Thickening R A) (M : SheafOfModules.{0} R)
variable {U V P Q : Opens X} {x : X} {I : Type}

/-- The parameter of the thickening fixes the commutative multiplication on the coefficients. -/
def Pair (_T : Thickening R A) (M : SheafOfModules.{0} R) (U : Opens X) :=
  TrivSqZeroExt (Coeff R U) (Sec M U)

instance pairRing (U : Opens X) : CommRing (Pair T M U) := by
  let _ : CommRing (Coeff R U) := { (inferInstance : Ring (Coeff R U)) with
    mul_comm := fun a b => T.comm a b }
  let _ : Module (Coeff R U)ᵐᵒᵖ (Sec M U) := Module.compHom _
    ((RingHom.id (Coeff R U)).fromOpposite (fun a b => T.comm a b))
  let _ : IsCentralScalar (Coeff R U) (Sec M U) := ⟨fun _ _ => rfl⟩
  exact (inferInstance : CommRing (TrivSqZeroExt (Coeff R U) (Sec M U)))

def make (a : Coeff R U) (s : Sec M U) : Pair T M U := ⟨a,s⟩

namespace Pair
variable {T M}

abbrev fst (t : Pair T M U) : Coeff R U := TrivSqZeroExt.fst t

abbrev snd (t : Pair T M U) : Sec M U := TrivSqZeroExt.snd t

@[ext] theorem ext {a b : Pair T M U} (e : a.fst = b.fst) (h : a.snd = b.snd) : a = b :=
  TrivSqZeroExt.ext e h

theorem fst_mul (a b : Pair T M U) : (a * b).fst = a.fst * b.fst := rfl

theorem snd_mul (a b : Pair T M U) :
    (a * b).snd = a.fst • b.snd + b.fst • a.snd := rfl

theorem square (a b : Pair T M U) (ha : a.fst = 0) (hb : b.fst = 0) : a * b = 0 := by
  apply ext
  · rw [fst_mul,ha,zero_mul]; rfl
  · rw [snd_mul,ha,hb,zero_smul,zero_smul,add_zero]; rfl
end Pair

def incl (U : Opens X) : Coeff R U →+* Pair T M U where
  toFun a := make T M a 0
  map_zero' := rfl
  map_one' := rfl
  map_add' a b := Pair.ext rfl (show (0 : Sec M U) = 0 + 0 from (add_zero _).symm)
  map_mul' a b := by
    refine Pair.ext rfl ?_
    change (0 : Sec M U) = a • (0 : Sec M U) + b • (0 : Sec M U)
    rw [smul_zero,smul_zero,add_zero]

def proj (U : Opens X) : Pair T M U →+* Coeff R U where
  toFun t := t.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def nil (U : Opens X) : Sec M U →+ Pair T M U where
  toFun s := make T M 0 s
  map_zero' := rfl
  map_add' _ _ := Pair.ext (show (0 : Coeff R U) = 0 + 0 from (add_zero _).symm) rfl

theorem parts (t : Pair T M U) : incl T M U t.fst + nil T M U t.snd = t :=
  Pair.ext (add_zero _) (zero_add _)

theorem scale (a : Coeff R U) (b : Sec M U) :
    incl T M U a * nil T M U b = nil T M U (a • b) := by
  apply Pair.ext (mul_zero _)
  change a • b + (0 : Coeff R U) • (0 : Sec M U) = a • b
  rw [zero_smul,add_zero]
end Oka.Grauert.SplitExtension
