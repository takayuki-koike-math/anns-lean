module

public import ANNSUedaBridge.FormalModuleRecover
public import ANNSUedaBridge.FormalModuleStable
public import ANNSUedaBridge.FormalModuleReflection

/-! # ANNS IV.2.19. Compatible sections of the analytic finite stages, on all opens of the support -/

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

namespace Powers
variable (h : IsComplexSpace R) (hj : J.IsCoherent) (hm : Coherent M)
include h hj hm

theorem regular_of_levels (v : Family J M U)
    (e : ∀ n, Regular J (quotient J M n) (U := U)
      (fun p => atLevel J M p.val.val n (v p))) : Regular J M v := by
  intro p n
  let s : Vectors J (quotient J M n) U := ⟨fun p => atLevel J M p.val.val n (v p),e n⟩
  obtain ⟨A,t,a,g⟩ := local_representative h hj hm n s p
  obtain ⟨B,i,b,w,k⟩ := Oka.Transfer.epi_lifts (proj J M n) inferInstance A t p.val.val a
  refine ⟨B,w,b,?_⟩
  filter_upwards [g] with y u
  intro r l
  apply (detects h hj hm y.val n (v ⟨y,r⟩) (AdicCompletion.of _ _ (atGerm M l w))).mp
  refine (u r (i l)).trans ?_
  rw [AdicCompletion.map_of,atGerm_map]
  apply congrArg (AdicCompletion.of (J.atPoint y.val) (At (quotient J M n) y.val))
  change (proj J M n).val.app (op B) w = Coherence.cut (quotient J M n) i t at k
  exact (atGerm_cut (M := quotient J M n) i l t).symm.trans (congrArg (atGerm _ l) k.symm)

theorem joint {v w : Vectors J M U}
    (e : ∀ n, onVectors J (proj J M n) U v = onVectors J (proj J M n) U w) : v = w :=
  sections_ext fun p => jointly_injective h hj hm (v.val p) (w.val p)
    fun n => congrArg (fun t => t.val p) (e n)

/-- The sectionwise inverse-limit property, including uniqueness. -/
theorem compatible (z : ∀ n, Vectors J (quotient J M n) U)
    (e : ∀ n, onVectors J (down J M (Nat.le_succ n)) U (z (n+1)) = z n) :
    ∃! v : Vectors J M U, ∀ n, onVectors J (proj J M n) U v = z n := by
  have u (p : U) := recover_value h hj hm (x:=p.val.val) (fun n => (z n).val p)
    (fun n => congrArg (fun t => t.val p) (e n))
  choose v hv using u
  have r : Regular J M (U := U) v := by
    apply regular_of_levels h hj hm
    intro n
    have d : (fun p : U => atLevel J M p.val.val n (v p)) = (z n).val :=
      funext fun p => hv p n
    exact (congrArg (Regular J (quotient J M n) (U := U)) d).mpr (z n).property
  have t (n : ℕ) : onVectors J (proj J M n) U ⟨v,r⟩ = z n :=
    sections_ext fun p => hv p n
  exact ⟨⟨v,r⟩,t,fun _ l => joint h hj hm fun n => (l n).trans (t n).symm⟩

end Powers

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
