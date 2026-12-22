module

public import ANNSUedaBridge.FormalCylinderSections
public import ANNSUedaBridge.FormalCylinderLimit

/-! # ANNS IV.2.10. Reading the Taylor coefficients of finite-order analytic sections -/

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

abbrev FiniteSec (V : Opens U) (r n : ℕ) :=
  JetStage.Sec (equations U r) n (sliceOpen V r)

def projectionJet (V : Opens U) (r n : ℕ) : Series V r →+* FiniteSec V r n :=
  (JetStage.truncate (equations U r) n (sliceOpen V r)).comp (sections V r).toRingHom

variable {m n : ℕ}

def atJet (z : V) (r n : ℕ) : FiniteSec V r n →+* Jet (normal d r) n :=
  ((dense (up r z).val).jet n).comp
    ((Pi.evalRingHom _ (up r z)).comp (JetStage.sections (equations U r) n
      (sliceOpen V r)).subtype)

theorem finite_ext {s t : FiniteSec V r n} (h : ∀ z : V, atJet z r n s = atJet z r n t) :
    s = t := by
  apply Subtype.ext
  funext p
  obtain ⟨z,rfl⟩ := up_surjective V r p
  exact (dense (up r z).val).jet_injective n (h z)

theorem at_projection (s : Series V r) (z : V) (n : ℕ) :
    atJet z r n (projectionJet V r n s) = (block d r).truncation n (pointSeries r z s) := by
  rw [← expand_sections s z]
  exact (expand_jet (up r z).val ((sections V r s).val (up r z)) n).symm

theorem finite_rep (s : FiniteSec V r n) (x : V) :
    ∃ v : regular (along (addr V) r) x,
      ∀ᶠ z in 𝓝 x, cut r n v z = atJet z r n s := by
  obtain ⟨A,t,b,q⟩ := s.property (up r x)
  refine ⟨⟨_,around_regular t x b⟩,?_⟩
  filter_upwards [(up_cont V r).continuousAt.eventually
    (show ∀ᶠ y in 𝓝 (up r x).val.val, y ∈ A from A.isOpen.mem_nhds b),
    (up_open V r).continuous.continuousAt.eventually q] with z hz hq
  change Tower.take _ _ (around t z) = (dense (up r z).val).jet n (s.val (up r z))
  rw [around_eq t z hz,hq (up r z).property hz]
  rfl

theorem trunc_eq_iff {s t : PS r (G d)} :
    (block d r).truncation n s = (block d r).truncation n t ↔
      ∀ a : Index r, a.degree ≤ n → s.coeff a = t.coeff a := by
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,Block.truncation_kernel,
    mem_variablesIdeal_pow_iff]
  simp only [map_sub,sub_eq_zero,Nat.lt_succ_iff]

end FormalCylinder
end
end ANNS.ChapterIV.JetTopology
