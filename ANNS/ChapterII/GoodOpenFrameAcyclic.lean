module

public import ANNS.ChapterII.GoodOpenFrame

/-! # ANNS II.3.83. Acyclicity for sheaves rigid on contractible subopens. -/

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

namespace TopologicalComparison

open Comparison Comparison.Trace CategoryTheory.Abelian
attribute [local instance] has_ext
set_option maxHeartbeats 1100000

variable {U : ι → Opens X} {n : ℕ} (F : AbSheaf X)

theorem frameC_bijective (h : RigidOn F ⊤) (hu : Good U) (n : ℕ) :
    Function.Bijective (frameC F U n) := by
  constructor
  · intro a b he
    exact funext fun t ↦ (frameMap_bijective F h hu t).1 (congrFun he t)
  · intro a
    choose b hb using fun t ↦ (frameMap_bijective F h hu t).2 (a t)
    exact ⟨b,funext hb⟩

variable [ContractibleSpace X]

theorem frame_cover_positive (h : RigidOn F ⊤) (hu : Good U) (hc : iSup U = ⊤)
    (z : Hc F U (n+1)) : z = 0 := by
  obtain ⟨a,ha,rfl⟩ := cl_surj z
  obtain ⟨b,rfl⟩ := (frameC_bijective F h hu (n+1)).2 a
  have hb : d (model F) U (n+1) b = 0 := by
    apply (frameC_bijective F h hu (n+2)).1
    rw [frameC_d F hu,ha,map_zero]
  have : Subsingleton (Hc (model F) U (n+1)) :=
    good_positive hc hu (S F.obj ⊤) (Nat.succ_ne_zero n)
  obtain ⟨c,hc'⟩ := (cl_zero_iff b hb).mp (Subsingleton.elim _ _)
  exact (cl_zero_iff _ ha).mpr ⟨frameC F U n c,by rw [← frameC_d F hu,hc']⟩

theorem frame_global_positive (h : RigidOn F ⊤) (hr : GoodRefinements X) (n : ℕ) :
    Subsingleton (Global F (n+1)) := by
  apply subsingleton_of_forall_eq 0
  intro z
  obtain ⟨D,a,rfl⟩ := global_rep F (n+1) z
  obtain ⟨κ,V,hv,hg,⟨r⟩⟩ := hr D
  exact colimit_zero F (n+1) D.total hv r a (frame_cover_positive F h hg hv _)

theorem frame_positive [T2Space X] [ParacompactSpace X] (h : RigidOn F ⊤)
    (hr : GoodRefinements X) (n : ℕ) : Subsingleton (Hs F (n+1)) := by
  have := frame_global_positive F h hr n
  exact (global_bijective F (n+1)).2.subsingleton

end TopologicalComparison

end OrderedCech

end ANNS.ChapterII
