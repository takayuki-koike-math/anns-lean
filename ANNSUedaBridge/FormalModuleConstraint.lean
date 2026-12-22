module

public import ANNSUedaBridge.FormalModuleStalk
public import ANNS.ChapterIII.LocallyFreeCoherence
public import Oka.CoherentMaps

/-! # ANNS IV.2.19. Subsheaves specified by submodules of analytic stalks -/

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

namespace Constraint

variable (D : ∀ x : R.space, Submodule (LocalRing R x) (At M x))

/-- The subsheaf cut out by stalkwise conditions. -/
def sub : M.Submodule where
  obj U := {
    carrier := {t | ∀ (x : R.space) (b : x ∈ U.unop), atGerm M b t ∈ D x}
    zero_mem' := fun x b => by rw [map_zero]; exact (D x).zero_mem
    add_mem' := fun {s t} hs ht x b => by
      rw [map_add]
      exact (D x).add_mem (hs x b) (ht x b)
    smul_mem' := fun a t ht x b => by
      rw [atGerm_smul]
      exact (D x).smul_mem _ (ht x b) }
  map := by
    intro U V i t ht
    change ∀ (x : R.space) (b : x ∈ V.unop),
      atGerm M b (Coherence.cut M i.unop.le t) ∈ D x
    intro x b
    rw [atGerm_cut]
    exact ht x (i.unop.le b)
  isSheaf := by
    intro U t ht x b
    obtain ⟨V,i,hv,k⟩ := ht x b
    have l : atGerm M k (Coherence.cut M i.le t) ∈ D x := hv x k
    rwa [atGerm_cut] at l

abbrev obj := (sub D).toSheafOfModules
abbrev inc : obj D ⟶ M := (sub D).ι

def sectionOf (s : Coherence.Sec M B) (h : ∀ y (b : y ∈ B), atGerm M b s ∈ D y) :
    Coherence.Sec (obj D) B := ⟨s,h⟩

theorem mem (s : Coherence.Sec (obj D) B) (b : x ∈ B) :
    atGerm M b ((inc D).val.app (op B) s) ∈ D x :=
  (show (sub D).toSubmodule.obj (op B) from s).property x b

theorem injective (x : R.space) : Injective (atMap (inc D) x) :=
  (TensorStalk.mono_iff (X := R.space.toRingedSpace) (inc D)).mp inferInstance x

theorem point (x : R.space) (z : At (obj D) x) :
    atMap (inc D) x z ∈ D x := by
  obtain ⟨B,_,b,s,rfl⟩ := atGerm_exists (obj D) (show x ∈ (⊤ : Opens R.space) from trivial) z
  rw [atGerm_map]
  exact mem D s b

/-- Every prescribed germ is represented on some neighborhood by
a section satisfying the same constraint at every point. -/
def Local : Prop :=
  ∀ x (z : At M x), z ∈ D x → ∃ (B : Opens R.space) (b : x ∈ B)
    (s : Coherence.Sec M B), atGerm M b s = z ∧ ∀ y (u : y ∈ B), atGerm M u s ∈ D y

theorem range (h : Local D) (x : R.space) : LinearMap.range (atMap (inc D) x) = D x := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨s,rfl⟩
    exact point D x s
  · intro z hz
    obtain ⟨B,b,s,e,t⟩ := h x z hz
    exact ⟨atGerm (obj D) b (sectionOf D s t),(atGerm_map _ _ _).trans e⟩

theorem coherent (k : Coherent M) (h : LocallyFinitelyGenerated (obj D)) : Coherent (obj D) :=
  (coherent_iff_oka _).mpr
    (Oka.AnalyticSheaf.coherent_of_mono _ (inc D) (isFiniteType_of_local h)
      ((coherent_iff_oka _).mp k))

end Constraint

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
