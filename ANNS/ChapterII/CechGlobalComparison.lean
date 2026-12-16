module

public import ANNS.ChapterII.CechGlobalLifting

/-! # ANNS II.3.79(iii). Global Čech comparison over paracompact Hausdorff spaces -/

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

variable {T : ShortComplex (AbSheaf X)}
variable [T2Space X] [ParacompactSpace X]

theorem global_inj_step (h : T.ShortExact) [Injective T.X₂]
    (ih : Function.Injective (globalMap T.X₃ n)) :
    Function.Injective (globalMap T.X₁ (n+1)) := by
  apply (injective_iff_map_eq_zero (globalMap T.X₁ (n+1)).hom).mpr
  intro z hz
  obtain ⟨D,y,rfl⟩ := global_rep T.X₁ _ z
  obtain ⟨a,ha,rfl⟩ := cl_surj y
  change globalMap _ _ (leg T.X₁.obj _ D.total (cl a ha)) = 0 at hz
  rw [global_apply] at hz
  obtain ⟨b,hb,he⟩ := shift_kernel h D.total a ha hz
  have hw := ih ((global_apply T.X₃ n D.total _).trans (he.trans (map_zero _).symm))
  obtain ⟨E,r,er⟩ := global_zero_refine T.X₃ n D.total _ hw
  rw [cl_pull] at er
  let a' := pull T.X₁.obj r (n+1) a
  let b' := pull T.X₂.obj r n b
  have ha' : d T.X₁ E.family (n+1) a' = 0 := by
    unfold a'
    rw [d_pull r a,ha,map_zero]
  have hb' : d T.X₂ E.family n b' = cm E.family T.f (n+1) a' := by
    unfold a' b'
    rw [d_pull r b,hb,cm_pull]
  have ez : cl (cm E.family T.g n b') (shift_closed b' a' hb') = 0 :=
    (cl_eq_mk _ _ _ _ (cm_pull r T.g b)).trans er
  rw [← leg_apply _ _ D.total E.total r,cl_pull]
  exact global_cancel h E.total a' ha' b' hb' ez

theorem global_bijective (F : AbSheaf X) (n : ℕ) :
    Function.Bijective (globalMap F n) := by
  induction n generalizing F with
  | zero =>
    rw [global_zero]
    let e := theorem_3_79_zero F
    exact ⟨(AddCommGrpCat.mono_iff_injective e.hom).mp inferInstance,
      (AddCommGrpCat.epi_iff_surjective e.hom).mp inferInstance⟩
  | succ n ih =>
    have ih' := ih (row F).X₃
    have hi := global_inj_step (T := row F) (n := n) (seq F) ih'.1
    have hs := global_surj_step (T := row F) (n := n) (seq F) ih'.2
    change Function.Bijective (globalMap (row F).X₁ (n+1))
    exact ⟨hi,hs⟩

theorem theorem_3_79_iii (F : AbSheaf X) (n : ℕ) : IsIso (globalMap F n) := by
  have h := global_bijective F n
  have : Mono (globalMap F n) := (AddCommGrpCat.mono_iff_injective _).mpr h.1
  have : Epi (globalMap F n) := (AddCommGrpCat.epi_iff_surjective _).mpr h.2
  exact isIso_of_mono_of_epi _

def globalIso (F : AbSheaf X) (n : ℕ) : Global F n ≅ AddCommGrpCat.of (Hs F n) :=
  have := theorem_3_79_iii F n
  asIso (globalMap F n)

end Comparison

end OrderedCech

end ANNS.ChapterII
