module

public import ANNSUedaBridge.FormalModuleBound

/-! # ANNS IV.2.19. Lifting corrections inside I^(n+1) M, on the same Stein open -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open ModuleTower
namespace FormalSpace.Completed
open JetStage

variable {M N P : Sh R} {L : Type}

open CategoryTheory.Limits

theorem lift_epi (h : IsComplexSpace R)
    (u : Oka.Grauert.SteinOpen (ThickModel.functions h) B) (f : M ⟶ N) [Epi f]
    (hm : Coherent M) (hn : Coherent N) :
    Surjective (Oka.Transfer.action f B) :=
  OpenTower.lift_sections h u (S := ShortComplex.mk (kernel.ι f) f (kernel.condition f))
    (ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel f) inferInstance inferInstance)
    (ker_coherent f hm hn)

namespace Powers

def along (J : DefiningIdeal R) (f : M ⟶ N) (n : ℕ) : obj J M n ⟶ obj J N n where
  val := {
    app U := ModuleCat.ofHom (X := (obj J M n).val.obj U) (Y := (obj J N n).val.obj U)
      (((inc J M n ≫ f).val.app U).hom.codRestrict ((Constraint.sub (condition J N n)).obj U)
        (by
          intro s y b
          change atGerm N b (f.val.app U ((inc J M n).val.app U s)) ∈ condition J N n y
          rw [← atGerm_map]
          have t := Constraint.mem (condition J M n) s b
          unfold condition at t ⊢
          rw [← zero_reduce] at t ⊢
          exact (show reduce (J.atPoint y) (At N y) n _ = _ from
            congrArg ((atMap f y).reduceModIdeal (J.atPoint y ^ (n+1))) t).trans
            (map_zero _)))
    naturality := by
      intro U V g
      ext s
      exact Subtype.ext (Oka.Transfer.action_res (inc J M n ≫ f) g.unop.le s) }

theorem along_comp (J : DefiningIdeal R) (f : M ⟶ N) (n : ℕ) :
    along J f n ≫ inc J N n = inc J M n ≫ f := by
  ext
  rfl

theorem along_epi (h : IsComplexSpace R) (hj : J.IsCoherent)
    (f : M ⟶ N) [Epi f] (hm : Coherent M) (n : ℕ) :
    Epi (along J f n) := by
  apply (TensorStalk.epi_iff (X := R.space.toRingedSpace) _).mpr
  intro x t
  obtain ⟨z,k,e⟩ := part_lift (J.atPoint x) (atMap f x) (at_surjective f x)
    (n := n) (Constraint.point (condition J N n) x t)
  rw [← image h hj hm] at k
  obtain ⟨w,rfl⟩ := k
  refine ⟨w,at_injective (inc J N n) x ?_⟩
  rw [← comp_at,along_comp,comp_at]
  exact e

theorem correct (h : IsComplexSpace R) (hj : J.IsCoherent)
    (u : Oka.Grauert.SteinOpen (ThickModel.functions h) B)
    (f : M ⟶ N) [Epi f] (hm : Coherent M) (hn : Coherent N)
    (t : Coherence.Sec N B)
    (v : ∀ x (b : x ∈ B), atGerm N b t ∈ part (J.atPoint x) (At N x) n) :
    ∃ s : Coherence.Sec M B, Oka.Transfer.action f B s = t ∧
      ∀ x (b : x ∈ B), atGerm M b s ∈ part (J.atPoint x) (At M x) n := by
  have := along_epi h hj f hm n
  let w := Constraint.sectionOf (condition J N n) t v
  obtain ⟨a,e⟩ := lift_epi h u (along J f n) (coherent h hj hm n) (coherent h hj hn n) w
  exact ⟨(inc J M n).val.app (op B) a,
    congrArg (Oka.Transfer.action (inc J N n) B) e,
    fun _ b => Constraint.mem _ a b⟩
end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
