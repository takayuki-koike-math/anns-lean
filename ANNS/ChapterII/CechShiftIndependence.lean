module

public import ANNS.ChapterII.CechComparisonBase
public import ANNS.ChapterII.CechShiftSequence

/-! # ANNS II.3.79. Independence of the primitive and of the representative -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII

universe u

open scoped Simplicial
open _root_.AlgebraicTopology
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace OrderedCech

variable {X : TopCat.{u}} {ι κ τ : Type u}

namespace Comparison

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000

variable {F G L : AbSheaf X} {U : ι → Opens X} {V : κ → Opens X} {n : ℕ}

variable {T R : ShortComplex (AbSheaf X)} (s : Stage X n) (h : T.ShortExact)
    (hu : iSup U = ⊤)

def value (b : A T.X₂ U n) (hb : d T.X₃ U n (cm U T.g n b) = 0) : Hs T.X₁ (n+1) :=
  connectingS h n (s.k T.X₃ hu (cl (cm U T.g n b) hb))

theorem value_eq (b b' : A T.X₂ U n)
    (hb : d T.X₃ U n (cm U T.g n b) = 0) (hb' : d T.X₃ U n (cm U T.g n b') = 0)
    (w : A T.X₂ U n) (hw : d T.X₂ U n w = 0)
    (he : cm U T.g n b - cm U T.g n b' = cm U T.g n w) :
    value s h hu b hb = value s h hu b' hb' := by
  have e : cl (cm U T.g n b) hb - cl (cm U T.g n b') hb' = hm U T.g n (cl w hw) := by
    rw [← cl_sub,cl_cm]
    exact cl_eq_mk _ _ _ _ he
  unfold value
  apply sub_eq_zero.mp
  rw [← map_sub,← map_sub,e,s.natural]
  exact connectingS_zero h _

theorem value_congr (a a' : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
    (ha' : d T.X₁ U (n+1) a' = 0) (he : cl a ha = cl a' ha')
    (b b' : A T.X₂ U n)
    (hb : d T.X₂ U n b = cm U T.f (n+1) a)
    (hb' : d T.X₂ U n b' = cm U T.f (n+1) a') :
    value s h hu b (shift_closed b a hb) = value s h hu b' (shift_closed b' a' hb') := by
  obtain ⟨t,ht⟩ := (cl_change ha ha').mp he
  apply value_eq s h hu _ _ _ _ (b-b'-cm U T.f n t)
  · rw [map_sub,map_sub,hb,hb',d_cm,ht,map_sub,sub_self]
  · rw [map_sub,cm_complex,sub_zero,map_sub]

theorem value_add (b b' : A T.X₂ U n)
    (hb : d T.X₃ U n (cm U T.g n b) = 0) (hb' : d T.X₃ U n (cm U T.g n b') = 0) :
    value s h hu (b+b') (by rw [map_add,map_add,hb,hb',add_zero]) =
    value s h hu b hb + value s h hu b' hb' := by
  unfold value
  rw [← map_add,← map_add,← cl_add]
  exact congrArg _ (congrArg _ (cl_eq_mk _ _ _ _ (map_add _ _ _)))

theorem value_refine (r : Refinement U V) (hv : iSup V = ⊤)
    (b : A T.X₂ U n) (hb : d T.X₃ U n (cm U T.g n b) = 0) :
    value s h hv (pull T.X₂.obj r n b)
      (by rw [cm_pull,d_pull r (cm _ _ _ _),hb,map_zero]) = value s h hu b hb := by
  unfold value
  rw [← s.refine r hu hv,cl_pull]
  exact congrArg _ (congrArg _ (cl_eq_mk _ _ _ _ (cm_pull r T.g b)))

theorem value_natural (k : R.ShortExact) (φ : T ⟶ R)
    (b : A T.X₂ U n) (hb : d T.X₃ U n (cm U T.g n b) = 0) :
    value s k hu (cm U φ.τ₂ n b)
      (by rw [cm_comp,φ.comm₂₃,← cm_comp,d_cm,hb,map_zero]) =
      Sheaf.H.map φ.τ₁ (n+1) (value s h hu b hb) := by
  have e : cm U R.g n (cm U φ.τ₂ n b) = cm U φ.τ₃ n (cm U T.g n b) := by
    rw [cm_comp,φ.comm₂₃,cm_comp]
  unfold value connectingS
  rw [← Sheaf.H.δ_naturality n (n+1) rfl h k φ,← s.natural,cl_cm]
  exact congrArg _ (congrArg _ (cl_eq_mk _ _ _ _ e))

end Comparison

end OrderedCech

end ANNS.ChapterII
