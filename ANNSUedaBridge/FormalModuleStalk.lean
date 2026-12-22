module

public import ANNSUedaBridge.FormalModuleTrunc
public import ANNSUedaBridge.FormalAdicProposition
public import ANNS.ChapterII.TensorStalkPoint

/-! # ANNS IV.2.19. The analytic stalk and its two compatible scalar presentations -/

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

abbrev Sh (R : LocRingSpC) := SheafOfModules.{0} (ComplexGeometry.structureSheaf R)

variable {M N P : Sh R} {L : Type}

abbrev At (M : Sh R) (x : R.space) :=
  Descent.Twist.LocalCoordinates.stalk (X := R.space.toRingedSpace) M x

abbrev atMap (f : M ⟶ N) (x : R.space) :=
  TensorStalk.pointMap (X := R.space.toRingedSpace) x f

abbrev atGerm (M : Sh R) (b : x ∈ B) : Coherence.Sec M B →+ At M x :=
  Coherence.germ M b

theorem atGerm_map (f : M ⟶ N) (b : x ∈ B) (s : Coherence.Sec M B) :
    atMap f x (atGerm M b s) = atGerm N b (f.val.app (op B) s) :=
  TensorStalk.pointMap_germ (X := R.space.toRingedSpace) f b s

theorem atGerm_smul (b : x ∈ B) (a : Sections R.space B) (s : Coherence.Sec M B) :
    atGerm M b (a • s) = germAt R b a • atGerm M b s :=
  Descent.Twist.LocalCoordinates.germ_smul (X := R.space.toRingedSpace) (M := M) b a s

theorem atGerm_cut (i : A ≤ B) (b : x ∈ A) (s : Coherence.Sec M B) :
    atGerm M b (Coherence.cut M i s) = atGerm M (i b) s :=
  germ_cut i b s

theorem atGerm_exists (M : Sh R) (b : x ∈ B) (z : At M x) :
    ∃ A : Opens R.space, ∃ (_ : A ≤ B) (a : x ∈ A) (s : Coherence.Sec M A),
      atGerm M a s = z :=
  smaller (M := M) b z

theorem scalar (a : LocalRing R x) (z : At M x) :
    a • z = (show fiber M x from forgetStalk R x a • (show fiber M x from z)) := by
  obtain ⟨U,u,r,rfl⟩ := R.space.presheaf.exists_germ_eq a
  obtain ⟨B,i,b,s,rfl⟩ := atGerm_exists M u z
  let t := R.space.presheaf.map (homOfLE i).op r
  rw [← R.space.presheaf.germ_res_apply (homOfLE i) x b r, forgetStalk_germ]
  exact (atGerm_smul b t s).symm.trans (germ_act (M := M) b t s)

theorem spans [Fintype L] (s : L → Coherence.Sec M B) :
    Spans M s ↔ ∀ (x : R.space) (b : x ∈ B) (z : At M x),
      ∃ a : L → LocalRing R x, ∑ i, a i • atGerm M b (s i) = z := by
  rw [spans_iff]
  constructor
  · intro h x b z
    obtain ⟨t,e⟩ := h x b z
    refine ⟨fun i => (forgetStalk R x).symm (t i), Eq.trans ?_ e⟩
    apply Finset.sum_congr rfl
    intro i _
    rw [scalar,RingEquiv.apply_symm_apply]
    rfl
  · intro h x b z
    obtain ⟨t,e⟩ := h x b z
    refine ⟨fun i => forgetStalk R x (t i), Eq.trans ?_ e⟩
    exact Finset.sum_congr rfl fun i _ => (scalar (t i) (atGerm M b (s i))).symm

theorem finite_stalk (h : LocallyFinitelyGenerated M) (x : R.space) :
    Module.Finite (LocalRing R x) (At M x) := by
  obtain ⟨B,b,r,s,e⟩ := h x
  refine Module.Finite.of_surjective (Fintype.linearCombination (LocalRing R x)
    (fun i => atGerm M b (s i))) ?_
  intro z
  obtain ⟨a,ha⟩ := (spans s).mp e x b z
  exact ⟨a,ha⟩

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
