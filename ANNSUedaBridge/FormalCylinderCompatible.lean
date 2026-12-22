module

public import ANNSUedaBridge.FormalCylinderFiniteQuotient

/-! # ANNS IV.2.10. Recovering formal series on a fixed open from all finite thickenings -/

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

open scoped Classical
namespace FormalCylinder

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence FormalPrinciple.Change Tower

open Oka.AnalyticSheaf
open FormalDisc
variable {d r : ℕ} {U : Opens (E d)} {V W : Opens U}

open ANNS.FormalPowerSeries
variable {m n : ℕ}

/-- No choice of local representatives remains in the compatibility condition. -/
def Compatible (t : ∀ n, FiniteSec V r n) : Prop :=
  ∀ {m n : ℕ} (e : m ≤ n), JetStage.recut (equations U r) e (sliceOpen V r) (t n) = t m

theorem projection_compatible (s : Series V r) :
    Compatible (fun n => projectionJet V r n s) :=
  fun e => JetStage.recut_truncate e (sections V r s)

def fromCompatible (t : ∀ n, FiniteSec V r n) (h : Compatible t) :
    Limit (variableIdeal V r) :=
  ⟨fun n => (finite V r n).symm (t n), by
    intro n m e
    apply (finite V r m).injective
    rw [← finite_compatible,RingEquiv.apply_symm_apply,RingEquiv.apply_symm_apply,h e]⟩

theorem compatible_iff (t : ∀ n, FiniteSec V r n) :
    Compatible t ↔ ∃! s : Series V r, ∀ n, projectionJet V r n s = t n := by
  constructor
  · intro h
    obtain ⟨s,hs⟩ := (complete_series r (HolRing V)).surjective (fromCompatible t h)
    refine ⟨s,fun n => ?_,fun u hu => (complete_series r (HolRing V)).injective ?_⟩
    · exact (congrArg (finite V r n) (congrArg (level _ n) hs)).trans
        ((finite V r n).apply_symm_apply (t n))
    · rw [hs]
      exact Tower.ext fun n => (finite V r n).injective
        ((hu n).trans ((finite V r n).apply_symm_apply (t n)).symm)
  · rintro ⟨s,hs,_⟩
    rw [← funext hs]
    exact projection_compatible s

theorem section_complete (V : Opens U) (r : ℕ) :
    Bijective (Tower.of (vanishing V r)) := by
  let e := DenseMap.of_equiv (sections V r) (variables_map V r)
  have h := (complete_series r (HolRing V))
  have eq : Tower.of (vanishing V r) =
      (e.onLimit.comp (Tower.of (variableIdeal V r))).comp (sections V r).symm.toRingHom := by
    apply RingHom.ext
    intro s
    obtain ⟨t,rfl⟩ := (sections V r).surjective s
    exact congrArg (e.onLimit.comp (Tower.of (variableIdeal V r)))
      ((sections V r).symm_apply_apply t).symm
  rw [eq]
  exact (e.bijective.comp h).comp (sections V r).symm.bijective

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
