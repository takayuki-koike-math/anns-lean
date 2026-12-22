module

public import ANNSUedaBridge.FormalIVDenominator
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Topology.Compactness.Compact

/-! # ANNS IV.2.14. From local finite generation to a common finite subideal -/

@[expose] public section
noncomputable section
open Function Set
open scoped Classical
namespace ANNS.ChapterIV.SteinLimit
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 5200

variable {A B : Type*} [CommRing A] [CommRing B]

theorem finite_subideal [IsNoetherianRing B] (f : A →+* B) (I : Ideal A) :
    ∃ J : Ideal A, J ≤ I ∧ J.FG ∧ I.map f ≤ J.map f := by
  have e : (Submodule.span B (f '' (I : Set A))).FG := IsNoetherian.noetherian _
  obtain ⟨s,hs,hg⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp e
  choose g h l using fun t : s => hs t.property
  refine ⟨Ideal.span (range g),Ideal.span_le.mpr ?_,Submodule.fg_span (finite_range _),?_⟩
  · rintro _ ⟨t,rfl⟩
    exact h t
  change Submodule.span B (f '' (I : Set A)) ≤ _
  rw [hg]
  refine Submodule.span_le.mpr fun t ht => ?_
  rw [← (show f (g ⟨t,ht⟩) = t from l _)]
  exact Ideal.mem_map_of_mem _ (Ideal.subset_span (mem_range_self _))

open Topology Filter

theorem gather {X : Type*} [TopologicalSpace X] [CompactSpace X] (I : Ideal A)
    (P : X → Ideal A → Prop) (mono : ∀ x, Monotone (P x))
    (h : ∀ x : X, ∃ J : Ideal A, J ≤ I ∧ J.FG ∧ ∀ᶠ y in 𝓝 x, P y J) :
    ∃ J : Ideal A, J ≤ I ∧ J.FG ∧ ∀ y, P y J := by
  choose J l f e using h
  let U (x : X) := interior {y | P y (J x)}
  have u (x : X) : x ∈ U x := mem_interior_iff_mem_nhds.mpr (e x)
  obtain ⟨s,g⟩ := isCompact_univ.elim_finite_subcover U (fun _ => isOpen_interior)
    (fun x _ => mem_iUnion.mpr ⟨x,u x⟩)
  refine ⟨s.sup J,Finset.sup_le (fun i _ => l i),?_,?_⟩
  · clear g
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty]; exact Submodule.fg_bot
    | @insert i s hi ih =>
      rw [Finset.sup_insert]
      exact Submodule.FG.sup (f i) ih
  · intro y
    obtain ⟨x,hx,hy⟩ := mem_iUnion₂.mp (g (mem_univ y))
    exact mono y (Finset.le_sup (f := J) hx) (interior_subset hy)

end ANNS.ChapterIV.SteinLimit
