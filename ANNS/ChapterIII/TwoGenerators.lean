module

public import ANNS.ChapterIII.PrincipalStalks
public import ANNS.ChapterIII.GlobalEquations

/-! # ANNS III.2.74. Two global generators, extension of ideals and principal charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace Resolution

open LocRingSpC Modification Cartier Cartier.Pullback LocalEquation Fractions
open scoped nonZeroDivisors

variable {I : DefiningIdeal R}

def pairIdeal (R : LocRingSpC) (s t : Sections R.space ⊤) : DefiningIdeal R :=
  DefiningIdeal.generated (R := R) ![s,t]

def singletonIdeal (R : LocRingSpC) (s : Sections R.space ⊤) : DefiningIdeal R :=
  DefiningIdeal.generated (R := R) (fun _ : Fin 1 ↦ s)

theorem pair_stalk (s t : Sections R.space ⊤) (p : R.space) :
    (pairIdeal R s t).atPoint p = Ideal.span {globalGerm R p s, globalGerm R p t} := by
  rw [pairIdeal,DefiningIdeal.generated_germs]
  apply congrArg Ideal.span
  ext z
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl rfl
    exact Or.inr rfl
  rintro (rfl|h)
  · exact ⟨0,rfl⟩
  obtain rfl := mem_singleton_iff.mp h
  exact ⟨1,rfl⟩

theorem singleton_stalk (s : Sections R.space ⊤) (p : R.space) :
    (singletonIdeal R s).atPoint p = Ideal.span {globalGerm R p s} := by
  rw [singletonIdeal,DefiningIdeal.generated_germs,Set.range_const]
  rfl

theorem singleton_principal (s : Sections R.space ⊤) (p : R.space) :
    ((singletonIdeal R s).atPoint p).IsPrincipal := by
  rw [singleton_stalk]
  exact ⟨⟨_,rfl⟩⟩

theorem pair_support (s t : Sections R.space ⊤) (p : R.space) :
    p ∈ (pairIdeal R s t).support ↔
      R.value (U := ⊤) ⟨p,trivial⟩ s = 0 ∧ R.value (U := ⊤) ⟨p,trivial⟩ t = 0 := by
  rw [pairIdeal,DefiningIdeal.generated_support,Fin.forall_fin_two]
  rfl

theorem pull_pair (φ : T ⟶ R) (s t : Sections R.space ⊤) :
    extendIdeal φ (pairIdeal R s t) =
      pairIdeal T (LocalCoordinates.pull φ s) (LocalCoordinates.pull φ t) := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [extended_stalk,pair_stalk,pair_stalk,Ideal.map_span,image_insert_eq,image_singleton,
    ← local_global,← local_global]

theorem left_generator {s t : Sections R.space ⊤} (h : s ∣ t) :
    pairIdeal R s t = singletonIdeal R s := by
  apply DefiningIdeal.ext_stalk
  intro p
  rw [pair_stalk,singleton_stalk]
  refine le_antisymm (Ideal.span_le.mpr ?_)
    (Ideal.span_mono (singleton_subset_iff.mpr (mem_insert _ _)))
  rintro _ (rfl|e)
  · exact Ideal.subset_span (mem_singleton _)
  obtain rfl := mem_singleton_iff.mp e
  exact Ideal.mem_span_singleton.mpr (map_dvd _ h)

theorem right_generator {s t : Sections R.space ⊤} (h : t ∣ s) :
    pairIdeal R s t = singletonIdeal R t := by
  rw [← left_generator (R := R) h]
  apply DefiningIdeal.ext_stalk
  intro p
  rw [pair_stalk,pair_stalk,Set.pair_comm]

end Resolution

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
