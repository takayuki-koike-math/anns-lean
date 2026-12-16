module

public import ANNS.ChapterII.CechShiftIndependence

/-! # ANNS II.3.79. Constructing the next comparison by a representative in an injective sheaf -/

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

structure Lift (T : ShortComplex (AbSheaf X)) (U : ι → Opens X) (n : ℕ)
    (z : Hc T.X₁ U (n+1)) where
  a : A T.X₁ U (n+1)
  ha : d T.X₁ U (n+1) a = 0
  eq : cl a ha = z
  b : A T.X₂ U n
  hb : d T.X₂ U n b = cm U T.f (n+1) a

def chooseLift (T : ShortComplex (AbSheaf X)) [Injective T.X₂]
    (hu : iSup U = ⊤) (z : Hc T.X₁ U (n+1)) : Lift T U n z := by
  apply Classical.choice
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨b,hb⟩ := shift_down T hu a ha
  exact ⟨a,ha,rfl,b,hb⟩

variable [Injective T.X₂]

def stepVal (z : Hc T.X₁ U (n+1)) : Hs T.X₁ (n+1) :=
  let l := chooseLift T hu z
  value s h hu l.b (shift_closed l.b l.a l.hb)

theorem step_spec (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
    (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a) :
    stepVal s h hu (cl a ha) = value s h hu b (shift_closed b a hb) := by
  let l := chooseLift T hu (cl a ha)
  exact value_congr s h hu l.a a l.ha ha l.eq l.b b l.hb hb

def stepHom : Hc T.X₁ U (n+1) →+ Hs T.X₁ (n+1) :=
  AddMonoidHom.mk' (stepVal s h hu) (by
    intro x y
    obtain ⟨a,ha,rfl⟩ := cl_surj x
    obtain ⟨a',ha',rfl⟩ := cl_surj y
    obtain ⟨b,hb⟩ := shift_down T hu a ha
    obtain ⟨b',hb'⟩ := shift_down T hu a' ha'
    have e : d T.X₂ U n (b+b') = cm U T.f (n+1) (a+a') := by rw [map_add,hb,hb',map_add]
    rw [← cl_add,step_spec s h hu _ _ _ e,step_spec s h hu a ha b hb,
      step_spec s h hu a' ha' b' hb']
    exact value_add s h hu b b' _ _)

theorem step_natural (k : R.ShortExact) [Injective R.X₂] (φ : T ⟶ R)
    (z : Hc T.X₁ U (n+1)) :
    stepHom s k hu (hm U φ.τ₁ (n+1) z) = Sheaf.H.map φ.τ₁ (n+1) (stepHom s h hu z) := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨b,hb⟩ := shift_down T hu a ha
  have e : d R.X₂ U n (cm U φ.τ₂ n b) = cm U R.f (n+1) (cm U φ.τ₁ (n+1) a) := by
    rw [d_cm,hb,cm_comp,cm_comp,φ.comm₁₂]
  change stepVal s k hu _ = Sheaf.H.map _ _ (stepVal s h hu _)
  rw [cl_cm,step_spec s k hu _ _ _ e,step_spec s h hu a ha b hb]
  exact value_natural s h hu k φ b _

theorem step_refine (r : Refinement U V) (hv : iSup V = ⊤) (z : Hc T.X₁ U (n+1)) :
    stepHom s h hv (onH T.X₁.obj r (n+1) z) = stepHom s h hu z := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨b,hb⟩ := shift_down T hu a ha
  have e : d T.X₂ V n (pull T.X₂.obj r n b) =
      cm V T.f (n+1) (pull T.X₁.obj r (n+1) a) := by rw [d_pull r b,hb,cm_pull]
  change stepVal s h hv _ = stepVal s h hu _
  rw [cl_pull,step_spec s h hv _ _ _ e,step_spec s h hu a ha b hb]
  exact value_refine s h hu r hv b _

end Comparison

end OrderedCech

end ANNS.ChapterII
