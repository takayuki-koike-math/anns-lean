module

public import ANNS.ChapterII.CechGlobalComparison
public import ANNS.ChapterII.CechGlobalCoefficients

/-! # ANNS II.3.80. A representative of the global Čech connecting morphism without a Leray cover -/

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

variable (h : T.ShortExact)

/-- The global connecting map. The elementwise computation below eliminates
the inverse comparison from this definition, refining the cover once. -/
def globalBoundary (h : T.ShortExact) (n : ℕ) :
    Global T.X₃ n ⟶ Global T.X₁ (n+1) :=
  globalMap T.X₃ n ≫ AddCommGrpCat.ofHom (connectingS h n) ≫ (globalIso T.X₁ (n+1)).inv

theorem globalBoundary_apply (n : ℕ) (z : Global T.X₃ n) :
    globalMap T.X₁ (n+1) (globalBoundary h n z) =
      connectingS h n (globalMap T.X₃ n z) := by
  change (globalIso T.X₁ (n+1)).hom ((globalIso T.X₁ (n+1)).inv
    (connectingS h n (globalMap T.X₃ n z))) = _
  rw [← ConcreteCategory.comp_apply,Iso.inv_hom_id]
  rfl

theorem globalBoundary_leg (hl : Leray T.X₁ U) (n : ℕ) (z : Hc T.X₃ U n) :
    globalBoundary h n (leg T.X₃.obj n hl.1 z) =
      leg T.X₁.obj (n+1) hl.1 (connecting h hl n z) := by
  apply (global_bijective T.X₁ _).1
  rw [globalBoundary_apply,global_apply,global_apply]
  exact (boundary_compare h hl n z).symm

theorem globalBoundary_compute (h : T.ShortExact) (hu : iSup U = ⊤)
    (c : A T.X₃ U n) (hc : d T.X₃ U n c = 0) :
    ∃ (κ : Type u) (V : κ → Opens X) (hv : iSup V = ⊤) (r : Refinement U V)
      (b : A T.X₂ V n) (a : A T.X₁ V (n+1)) (ha : d T.X₁ V (n+1) a = 0),
      cm V T.g n b = pull T.X₃.obj r n c ∧
      cm V T.f (n+1) a = d T.X₂ V n b ∧
      globalBoundary h n (leg T.X₃.obj n hu (cl c hc)) =
        leg T.X₁.obj (n+1) hv (cl a ha) := by
  have := h.epi_g
  obtain ⟨κ,V,hv,r,b,hb⟩ := refine_lift T.g hu c
  have hc' : d T.X₃ V n (pull T.X₃.obj r n c) = 0 := by rw [d_pull r c,hc,map_zero]
  obtain ⟨a,ha,he⟩ := shift_up h b (by rw [hb]; exact hc')
  refine ⟨κ,V,hv,r,b,a,ha,hb,he.symm,?_⟩
  apply (global_bijective T.X₁ _).1
  rw [globalBoundary_apply,global_apply,global_apply,
    boundary_lift h hv _ hc' b hb a ha he.symm,← cl_pull,kappa_refine]

end Comparison

end OrderedCech

end ANNS.ChapterII
