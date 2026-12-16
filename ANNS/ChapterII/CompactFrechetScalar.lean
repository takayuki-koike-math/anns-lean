module

public import ANNS.ChapterII.CompactFrechetIso
public import ANNS.ChapterII.CompactTraceNaturality
public import Mathlib.Algebra.Module.TransferInstance

/-! # II.3.118. Canonical scalar multiplication on the cohomology of the center

The complex action transported from the countable limit is intrinsic.
It is induced by multiplication on the coefficient sheaf. In particular
this action does not depend on the choice of the cofinal sequence.
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.FrechetCech

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}
open ANNS.NonnegativeCohomology


theorem onCoh_natural (Z : Set X) {F G : AbSheaf X} (f : F ⟶ G) (U : ι → Opens X)
    (n : ℕ) (a : Hc F U n) :
    Trace.onCoh Z G U n (hm U f n a) =
      hm (Trace.tr Z ∘ U) (Trace.map Z f) n (Trace.onCoh Z F U n a) := by
  obtain ⟨c,hc,rfl⟩ := cl_surj a
  rw [cl_cm,Trace.cl_onC,Trace.cl_onC,cl_cm]
  apply cl_eq_mk
  funext t
  exact Trace.onSec_natural Z f (meet U t) (c t)

variable (F : AbSheaf X) [SectionSpaces F]

def scalar (z : ℂ) : F ⟶ F where
  hom :=
    { app := fun V ↦ AddCommGrpCat.ofHom {
        toFun := fun s : S F.obj V.unop ↦ z • s
        map_zero' := show z • (0 : S F.obj V.unop) = 0 from smul_zero z
        map_add' := fun (s t : S F.obj V.unop) ↦ smul_add z s t }
      naturality := by
        intro V W f
        ext s
        exact (SectionSpaces.smul (F := F) f.unop.le z s).symm }

theorem cechEquiv_smul (U : ι → Opens X) (n : ℕ) (z : ℂ) (a : Q F U n) :
    cechEquiv F U n (z • a) = hm U (scalar F z) n (cechEquiv F U n a) := by
  obtain ⟨b,rfl⟩ := (Bc F U n).mkQ_surjective a
  rw [← map_smul]
  exact (cl_cm (scalar F z) b.val (show d F U n b.val = 0 from b.property)).symm

namespace Sequence

variable {Z : Set X} {F : AbSheaf X} [SectionSpaces F]
    (P : ℕ → Along.Stage Z F) (h : ∀ m, Along.Smaller (P (m+1)) (P m)) (n : ℕ)

theorem centerLeg_smul (i : ℕ) (z : ℂ) (a : term P n i) :
    centerLeg P n i (z • a) =
      Sheaf.H.map (Trace.map Z (scalar F z)) n (centerLeg P n i a) := by
  change kappa _ n ((Trace.tr_cover_iff Z (P i).family).mpr (P i).covers)
    (Trace.onCoh Z F _ n (cechEquiv F (P i).family n (z • a))) = _
  rw [cechEquiv_smul,onCoh_natural,kappa_natural]
  rfl

theorem toCenter_smul (z : ℂ) (a : Limit P h n) :
    toCenter P h n (z • a) =
      Sheaf.H.map (Trace.map Z (scalar F z)) n (toCenter P h n a) := by
  obtain ⟨i,b,rfl⟩ := exists_rep P h n a
  rw [← map_smul,toCenter_leg,toCenter_leg,centerLeg_smul]

variable [Trace.PointSeparated Z] (hZ : IsCompact Z) (hc : Along.CoverCofinal P)

@[instance_reducible]
def centerModule : Module ℂ (Hs (Trace.inv Z F) n) :=
  (centerEquiv P h n hZ hc).symm.module ℂ

def centerLinear :
    letI := centerModule P h n hZ hc
    Limit P h n ≃ₗ[ℂ] Hs (Trace.inv Z F) n :=
  ((centerEquiv P h n hZ hc).symm.linearEquiv ℂ).symm

theorem centerLinear_apply (x : Limit P h n) :
    centerLinear P h n hZ hc x = toCenter P h n x := rfl

theorem centerModule_action (z : ℂ) (x : Hs (Trace.inv Z F) n) :
    letI := centerModule P h n hZ hc
    z • x = Sheaf.H.map (Trace.map Z (scalar F z)) n x := by
  let := centerModule P h n hZ hc
  obtain ⟨a,rfl⟩ := (centerLinear P h n hZ hc).surjective x
  rw [← map_smul]
  exact toCenter_smul P h n z a

end Sequence

end ANNS.ChapterII.OrderedCech.Comparison.FrechetCech
