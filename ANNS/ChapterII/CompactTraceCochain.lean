module

public import ANNS.ChapterII.CompactTraceSections

/-! # II.3.115. Restriction to the trace of an ordered cover -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.Trace

universe u

variable {X : TopCat.{u}} {ι κ : Type u} {n : ℕ}

variable (Z : Set X) (F : AbSheaf X)

def onC (U : ι → Opens X) (n : ℕ) : A F U n →ₗ[ℤ] A (inv Z F) (tr Z ∘ U) n where
  toFun a t := onSec Z F (meet U t) (a t)
  map_add' _ _ := by funext t; exact map_add _ _ _
  map_smul' _ _ := by funext t; exact map_zsmul _ _ _

variable {F : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X}

theorem onC_apply (a : A F U n) (t : Fin (n+1) → ι) :
    onC Z F U n a t = onSec Z F (meet U t) (a t) := rfl

theorem onC_pull (r : Refinement U V) (a : A F U n) :
    onC Z F V n (pull F.obj r n a) = pull (inv Z F).obj (refine Z r) n (onC Z F U n a) := by
  funext t
  exact onSec_res Z F (refine_le r t) (a (r.index ∘ t))

theorem d_onC (a : A F U n) :
    d (inv Z F) (tr Z ∘ U) n (onC Z F U n a) = onC Z F U (n+1) (d F U n a) := by
  funext t
  unfold d
  rw [coboundary_apply,onC_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x ↦ (-1:ℤ)^i.val • x)
    (onSec_res Z F (meet_le U i.succAbove t) (a (t ∘ i.succAbove))).symm

def restrictComplex (F : AbSheaf X) (U : ι → Opens X) :
    complex F.obj U ⟶ complex (inv Z F).obj (tr Z ∘ U) where
  f n := ModuleCat.ofHom (onC Z F U n)
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    have h := d_onC Z (F := F) (U := U) (n := i) a
    unfold d at h
    rw [coboundary_eq,coboundary_eq] at h
    exact h

abbrev onCoh (F : AbSheaf X) (U : ι → Opens X) (n : ℕ) :
    Hc F U n ⟶ Hc (inv Z F) (tr Z ∘ U) n :=
  HomologicalComplex.homologyMap (restrictComplex Z F U) n

theorem cl_onC (a : A F U n) (ha : d F U n a = 0) :
    onCoh Z F U n (cl a ha) = cl (onC Z F U n a) (by rw [d_onC,ha,map_zero]) := by
  have h : d (inv Z F) (tr Z ∘ U) n (onC Z F U n a) = 0 := by rw [d_onC,ha,map_zero]
  unfold d at ha h
  rw [coboundary_eq] at ha h
  exact rep_map _ n (restrictComplex Z F U) a ha h

theorem onCoh_pull (r : Refinement U V) (z : Hc F U n) :
    onCoh Z F V n (onH F.obj r n z) =
      onH (inv Z F).obj (refine Z r) n (onCoh Z F U n z) := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  rw [cl_pull,cl_onC,cl_onC,cl_pull]
  exact cl_eq_mk _ _ _ _ (onC_pull Z r a)

end ANNS.ChapterII.OrderedCech.Comparison.Trace
