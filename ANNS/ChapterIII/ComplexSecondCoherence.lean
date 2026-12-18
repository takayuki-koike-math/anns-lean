module

public import ANNS.ChapterIII.SpaceZeroSets
public import ANNS.ChapterIII.ClosedVanishingIdeal
public import ANNS.ChapterIII.OpenVanishingIdeal

/-! # ANNS III.2.163. Oka II on a general complex space before constructing its reduction -/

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

open IteratedQuotient

theorem finite_vanishing (hR : IsComplexSpace R) (h : AnalyticSubset R A) :
    LocallyFinitelyGenerated (vanishing R A).asModule := by
  apply (vanishing R A).finite_iff.mpr
  intro p
  obtain ⟨V,hv,n,s,hs⟩ := h p
  obtain ⟨d,D,k,g,b,hi,⟨y,rfl⟩,hb,f,hf⟩ := IteratedQuotient.presentation hR s p hv
  let I := equations (R := model D) g
  let t := fun i ↦ ClosedChart.pull b hb (s i)
  have e : ZeroSet (R := I.object) t = b.val.base ⁻¹' A := by
    ext z
    rw [in_zeros,Set.mem_preimage,hs ⟨b.val.base z,hb z⟩]
    exact forall_congr' fun i ↦ iff_of_eq (congrArg (· = 0) (pull_value b hb (s i) z))
  have ht : (Atlas.domain D).AnalyticSubset (I.j '' (b.val.base ⁻¹' A)) := by
    rw [← e,← joint_zeros g f t hf]
    exact (atlas_iff (Atlas.domain D)).mp (analytic_zeroSet _)
  have hfin := quotient_generators (Atlas.domain D) I (b.val.base ⁻¹' A) ht
  exact open_finite b A y ((DefiningIdeal.finite_iff _).mp hfin y)

theorem theorem_2_163 (hR : IsComplexSpace R) (h : AnalyticSubset R A) :
    (vanishing R A).IsCoherent :=
  hR.coherent.sub (vanishing R A).sub.ι (finite_vanishing hR h)

theorem common_generators (hR : IsComplexSpace R) (h : AnalyticSubset R A) (x : R.space) :
    ∃ (U : Opens R.space), x ∈ U ∧ ∃ (n : ℕ) (s : Fin n → Sections R.space U),
      (∀ i, s i ∈ (vanishing R A).onOpen U) ∧
        ∀ y (hy : y ∈ U), (vanishing R A).atPoint y =
          Ideal.span (Set.range fun i ↦ germAt R hy (s i)) := by
  obtain ⟨U,hx,n,s,hs⟩ := (theorem_2_163 hR h).1 x
  exact ⟨U,hx,n,fun i ↦ (s i).val,fun i ↦ (s i).property,
    fun _ hy ↦ (vanishing R A).atPoint_span s hs hy⟩

theorem analytic_iff_finite (hR : IsComplexSpace R) :
    AnalyticSubset R A ↔ (vanishing R A).support = A ∧
      LocallyFinitelyGenerated (vanishing R A).asModule :=
  ⟨fun h ↦ ⟨support_vanishing h,finite_vanishing hR h⟩,
    fun h ↦ h.1 ▸ analytic_support _ h.2⟩

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
