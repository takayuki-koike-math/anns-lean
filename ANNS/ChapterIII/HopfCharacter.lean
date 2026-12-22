module

public import ANNS.ChapterIII.HopfSphere
public import ANNS.ChapterIII.HandlePeriods

/-! # ANNS III.2.129. The single period on the Hopf quotient -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ProjectiveTopology
open ANNS.AlgebraicTopology ANNS.Projective ComplexTangent Topology Set Function
open scoped LinearAlgebra.Projectivization ContinuousMap Classical Simplicial
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1740000
set_option synthInstance.maxHeartbeats 250000
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {n m k q : ℕ}

open Metric
namespace Hopf
variable {a : ℝ} (ha : 0 < a) (hb : a < 1)

variable {D T : Type} [Group D] [Group T]
  {G : Type} [CommGroup G]

theorem character (e : D ≃* T × Multiplicative ℤ) [Subsingleton (T →* G)] (z : G) :
    ∃! f : D →* G, f (e.symm (1,Multiplicative.ofAdd 1)) = z := by
  let F : D →* G := (zpowersHom G z).comp ((MonoidHom.snd _ _).comp e.toMonoidHom)
  have hf : F (e.symm (1,Multiplicative.ofAdd 1)) = z := by
    change zpowersHom G z (e (e.symm _)).2 = _
    rw [MulEquiv.apply_symm_apply]
    change z ^ (1 : ℤ) = z
    rw [zpow_one]
  refine ⟨F,hf,fun g hg ↦ ?_⟩
  let g' := g.comp e.symm.toMonoidHom
  let f' := F.comp e.symm.toMonoidHom
  have hl : g'.comp (MonoidHom.inl T (Multiplicative ℤ)) =
      f'.comp (MonoidHom.inl T (Multiplicative ℤ)) := Subsingleton.elim _ _
  have hr : g'.comp (MonoidHom.inr T (Multiplicative ℤ)) =
      f'.comp (MonoidHom.inr T (Multiplicative ℤ)) := MonoidHom.ext_mint (hg.trans hf.symm)
  apply DFunLike.ext
  intro x
  obtain ⟨⟨t,k⟩,rfl⟩ := e.symm.surjective x
  change g' (t,k) = f' (t,k)
  rw [show (t,k) = (t,1)*(1,k) by simp,map_mul,map_mul]
  exact congrArg₂ (· * ·) (DFunLike.congr_fun hl t) (DFunLike.congr_fun hr k)

def loops (v : S) (x : Space ha hb) : Pi1 (Space ha hb) x ≃* (Pi1 S v × Multiplicative ℤ) := by
  let := sphere_path
  let e := (homeo ha hb).toHomotopyEquiv
  exact (Cell.Surface.transport e x).trans ((mini_7_1_iii (e x) (v,1)).trans
    ((productLoops v 1).trans (MulEquiv.prodCongr (MulEquiv.refl _) windingIso)))

end Hopf

end ANNS.ChapterIII.ProjectiveTopology
