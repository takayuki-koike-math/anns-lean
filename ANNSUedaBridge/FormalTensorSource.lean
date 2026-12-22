module

public import ANNSUedaBridge.FormalTensorPulled

/-! # ANNS IV.2.19. Every germ of the pullback is a finite sum of pure tensors -/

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

open PullbackStalk
open scoped TensorProduct

theorem generators {X Y : RingedSpace.{0}} (f : X ⟶ Y) (x : X) (M : Modules.Mod Y)
    (v : Descent.Twist.LocalCoordinates.stalk ((Modules.inverse f).obj M) x) :
    ∃ (I : Type) (_ : Fintype I) (a : I → X.presheaf.stalk x)
      (s : I → Descent.Twist.LocalCoordinates.stalk M (atBase f x)),
      (∑ i, a i • tensorGenerator f x M (s i)) = v := by
  let := algebra f x
  obtain ⟨z,rfl⟩ := (linearEquiv f x M).surjective v
  induction z using TensorProduct.inductionOn with
  | tmul a s =>
    refine ⟨Unit,inferInstance,fun _ => a,fun _ => s,?_⟩
    rw [Fintype.sum_unique]
    change a • linearEquiv f x M
      ((1 : X.presheaf.stalk x) ⊗ₜ[Y.presheaf.stalk (atBase f x)] s) = _
    rw [← map_smul,TensorProduct.smul_tmul',smul_eq_mul,mul_one]
  | add z v hz hv =>
    obtain ⟨I,t,a,s,e⟩ := hz
    obtain ⟨K,l,b,w,d⟩ := hv
    refine ⟨I ⊕ K,inferInstance,Sum.elim a b,Sum.elim s w,?_⟩
    rw [Fintype.sum_sum_type,map_add]
    exact congrArg₂ (· + ·) e d

theorem pulled_span (J : DefiningIdeal R) (p : J.base) (M : Sh R)
    (v : At (R:=object J) ((pull J).obj M) p) :
    ∃ (I : Type) (_ : Fintype I) (a : I → LocalRing (object J) p)
      (s : I → At M p.val), (∑ i, a i • pulled J M p (s i)) = v :=
  generators (ambient J) p M v


end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
