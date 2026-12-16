module

public import ANNS.ChapterII.CechComparisonLimit
public import ANNS.ChapterII.CechDerivedBoundary
public import ANNS.ChapterII.ParacompactLift

/-! # ANNS II.3.79(iii). Refinement and the two dimension shifts -/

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

theorem global_surj_step (h : T.ShortExact) [Injective T.X₂]
    (ih : Function.Surjective (globalMap T.X₃ n)) :
    Function.Surjective (globalMap T.X₁ (n+1)) := by
  intro y
  obtain ⟨w,rfl⟩ := connectingS_surj h n y
  obtain ⟨D,z,rfl⟩ := (global_onto_criterion _ _).mp ih w
  obtain ⟨c,hc,rfl⟩ := cl_surj z
  have := h.epi_g
  obtain ⟨κ,V,hv,r,b,hb⟩ := refine_lift T.g D.total c
  have hc' : d T.X₃ V n (pull T.X₃.obj r n c) = 0 := by rw [d_pull r c,hc,map_zero]
  obtain ⟨a,ha,he⟩ := shift_up h b (by rw [hb]; exact hc')
  refine ⟨leg T.X₁.obj (n+1) hv (cl a ha),?_⟩
  rw [global_apply,boundary_lift h hv _ hc' b hb a ha he.symm,← cl_pull,kappa_refine]

theorem global_cancel (h : T.ShortExact) (hu : iSup U = ⊤)
    (a : A T.X₁ U (n+1)) (ha : d T.X₁ U (n+1) a = 0)
    (b : A T.X₂ U n) (hb : d T.X₂ U n b = cm U T.f (n+1) a)
    (he : cl (cm U T.g n b) (shift_closed b a hb) = 0) :
    leg T.X₁.obj (n+1) hu (cl a ha) = 0 := by
  cases n with
  | zero =>
    rw [cancel_primitive h a ha b hb (cl_zero_degree hu _ _ he)]
    exact map_zero _
  | succ n =>
    obtain ⟨t,ht⟩ := (cl_zero_iff _ _).mp he
    have := h.epi_g
    obtain ⟨κ,V,hv,s,c,hc⟩ := refine_lift T.g hu t
    apply colimit_zero _ _ hu hv s
    rw [cl_pull]
    apply cancel_lift h _ _ (pull T.X₂.obj s _ b) _ c
    · rw [hc,d_pull s t,ht,cm_pull]
    · rw [d_pull s b,hb,cm_pull]

end Comparison

end OrderedCech

end ANNS.ChapterII
