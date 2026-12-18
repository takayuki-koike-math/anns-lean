module

public import ANNS.ChapterIII.Ruckert

/-! # ANNS III.2.37. Local finite generation detected by spanning the actual ideals in the local rings -/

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

namespace DefiningIdeal

variable (J : DefiningIdeal R)

open QuotientCoherence (germAt)

theorem inclusion_injective (p : R.space) : Function.Injective (J.inclusion p) :=
  (unitStalk (structureSheaf R) p).symm.injective.comp
    ((mono_iff_injective_stalkMap (X := R.space.toTopCat) J.sub.ι).mp inferInstance p)

theorem spans_of_atPoint (s : Fin n → Sec J.asModule U)
    (h : ∀ y (hy : y ∈ U), J.atPoint y ≤
      Ideal.span (Set.range fun i ↦ germAt R hy (s i).val)) : Spans J.asModule s := by
  apply (spans_iff s).mpr
  intro p hp z
  let t := (forgetStalk R p).symm (J.inclusion p z)
  have ht : t ∈ J.atPoint p := ⟨z,((forgetStalk R p).apply_symm_apply _).symm⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp (h p hp ht)
  refine ⟨fun i ↦ forgetStalk R p (c i), (J.inclusion_injective p) ?_⟩
  refine Eq.trans ?_ ((congrArg (forgetStalk R p) hc).trans
    ((forgetStalk R p).apply_symm_apply _))
  rw [map_sum,map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul,J.inclusion_germ]
  exact ((map_mul (forgetStalk R p) (c i) _).trans
    (congrArg (forgetStalk R p (c i) * ·) (forgetStalk_germ hp (s i).val))).symm

def FiniteAt (x : R.space) : Prop :=
  ∃ (U : Opens R.space), x ∈ U ∧ ∃ (n : ℕ) (s : Fin n → Sections R.space U),
    ∀ y (hy : y ∈ U), J.atPoint y = AnalyticGeometry.generatedAt (R := R) s hy

theorem finite_iff : LocallyFinitelyGenerated J.asModule ↔ ∀ p, J.FiniteAt p := by
  constructor
  · intro h p
    obtain ⟨V,hp,n,s,hs⟩ := h p
    exact ⟨V,hp,n,fun i ↦ (s i).val,fun _ hy ↦ J.atPoint_span s hs hy⟩
  intro h p
  obtain ⟨V,hp,n,s,hs⟩ := h p
  have ht (i : Fin n) : s i ∈ J.onOpen V := (J.onOpen_iff _).mpr fun y ↦
    (hs y.val y.property).ge (Ideal.subset_span (Set.mem_range_self i))
  let t : Fin n → Sec J.asModule V := fun i ↦ ⟨s i,ht i⟩
  exact ⟨V,hp,n,t,J.spans_of_atPoint t fun y hy ↦ (hs y hy).le⟩

end DefiningIdeal

end ANNS.ChapterIII.ComplexGeometry
