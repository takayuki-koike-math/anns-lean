module

public import ANNSUedaBridge.FormalModuleConstraint

/-! # ANNS IV.2.19. Coherence and openness of locally spanned conditions on germs -/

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

/-- A tuple of sections of the ambient module spans the prescribed
submodule at each point of B. -/
def Generates (s : L → Coherence.Sec M B) : Prop :=
  ∀ y (b : y ∈ B), D y = Submodule.span (LocalRing R y)
    (Set.range fun l => atGerm M b (s l))

def FiniteRows : Prop :=
  ∀ x : R.space, ∃ B : Opens R.space, x ∈ B ∧
    ∃ (m : ℕ) (s : Fin m → Coherence.Sec M B), Generates D s

variable {D}
theorem Generates.mem {s : L → Coherence.Sec M B} (g : Generates D s)
    (i : L) (y : R.space) (b : y ∈ B) : atGerm M b (s i) ∈ D y :=
  (g y b).ge (Submodule.subset_span (mem_range_self i))

theorem Generates.lift [Fintype L] {s : L → Coherence.Sec M B} (g : Generates D s) :
    Spans (obj D) (fun i => sectionOf D (s i) (g.mem i)) := by
  rw [spans]
  intro x b z
  have h := point D x z
  rw [g x b,Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨a,e⟩ := h
  refine ⟨a, injective D x ?_⟩
  rw [map_sum,←e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul,atGerm_map]
  rfl

theorem FiniteRows.coherent (g : FiniteRows D) (h : Coherent M) : Coherent (obj D) := by
  apply Constraint.coherent D h
  intro x
  obtain ⟨B,b,r,s,t⟩ := g x
  exact ⟨B,b,r,_,t.lift⟩

theorem FiniteRows.locality (g : FiniteRows D) : Local D := by
  intro x z h
  obtain ⟨B,b,r,s,t⟩ := g x
  rw [t x b,Submodule.mem_span_range_iff_exists_fun] at h
  obtain ⟨a,e⟩ := h
  obtain ⟨A,i,u,c,eq⟩ := coefficient_representatives (R := ComplexGeometry.structureSheaf R)
    b (fun j => forgetStalk R x (a j))
  let q : Coherence.Sec (obj D) A := ∑ j, c j • Coherence.cut (obj D) i
    (sectionOf D (s j) (t.mem j))
  refine ⟨A,u,(inc D).val.app (op A) q,?_,fun _ v => mem D q v⟩
  rw [← atGerm_map,← e]
  unfold q
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have d : germAt R u (c j) = a j :=
    (forgetStalk R x).injective ((forgetStalk_germ u (c j)).trans (eq j))
  rw [atGerm_smul,atGerm_cut,d,map_smul,atGerm_map]
  rfl

theorem Local.near (h : Local D) (b : x ∈ B) (s : Coherence.Sec M B)
    (e : atGerm M b s ∈ D x) :
    ∀ᶠ y in 𝓝 x, ∀ k : y ∈ B, atGerm M k s ∈ D y := by
  obtain ⟨A,a,t,d,v⟩ := h x _ e
  obtain ⟨W,w,i,j,l⟩ := agree_near (M := M) a b t s d
  filter_upwards [W.isOpen.mem_nhds w] with y hy
  intro k
  change Coherence.cut M i t = Coherence.cut M j s at l
  have u := congrArg (atGerm M hy) l
  rw [atGerm_cut,atGerm_cut] at u
  exact u ▸ v y (i hy)

end Constraint

end FormalSpace.Completed
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
