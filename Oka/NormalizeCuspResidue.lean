module

public import Oka.NormalizeFirstJet

/-! The conductor square of the cusp on residues is the inclusion of constants in the ring of dual numbers. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Polynomial HolGerm Third


namespace Cuspidal

def jet : weakRing →+* DualNumber ℂ :=
  firstJet.comp Cusp.parametrization.pullEquiv.toRingHom

theorem jet_surjective : Function.Surjective jet :=
  firstJet_surjective.comp Cusp.parametrization.pullEquiv.surjective

theorem upper_ker : Conductor.upper regularRing weakRing = RingHom.ker jet := by
  ext x
  obtain ⟨f,hf,e⟩ := parameter_representative x
  have j : jet x = (f 0,deriv f 0) :=
    (congrArg firstJet e).trans (firstJet_ofFun hf)
  rw [RingHom.mem_ker,j,upper_derivative hf e]
  constructor
  · rintro ⟨i,h⟩
    exact TrivSqZeroExt.ext i h.deriv
  intro h
  have i : deriv f 0 = 0 := congrArg TrivSqZeroExt.snd h
  exact ⟨congrArg TrivSqZeroExt.fst h,by
    have a := hf.differentiableAt.hasDerivAt
    rwa [i] at a⟩

def dual : (weakRing ⧸ Conductor.upper regularRing weakRing) ≃+* DualNumber ℂ :=
  (Ideal.quotEquivOfEq upper_ker).trans (RingHom.quotientKerEquivOfSurjective jet_surjective)

def scalar : (regularRing ⧸ Conductor.lower regularRing weakRing) ≃+* ℂ :=
  (Ideal.quotEquivOfEq lower_ker).trans (RingHom.quotientKerEquivOfSurjective atZero_surjective)

theorem dual_mk (x : weakRing) : dual (Ideal.Quotient.mk _ x) = jet x := rfl

theorem scalar_mk (x : regularRing) : scalar (Ideal.Quotient.mk _ x) = atZero x := rfl

theorem constant_residue (b : regularRing ⧸ Conductor.lower regularRing weakRing) :
    dual (Conductor.residue regularRing weakRing b) = (scalar b,0) := by
  obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Conductor.residue_mk,dual_mk,scalar_mk]
  obtain ⟨f,hf,e⟩ := parameter_representative (algebraMap regularRing weakRing r)
  have d := (regular_germ hf e).mp (Set.mem_range_self r)
  have v : atZero r = f 0 := (congrArg value e).trans (value_ofFun _ _)
  exact ((congrArg firstJet e).trans (firstJet_ofFun hf)).trans (TrivSqZeroExt.ext v.symm d.deriv)

theorem jet_parameter : jet parameter = (0,1) := by
  have h := firstJet_ofFun (show AnalyticAt ℂ id (0 : ℂ) from analyticAt_id)
  rw [(hasDerivAt_id (0 : ℂ)).deriv] at h
  exact (congrArg firstJet Cusp.weak_ratio_value).trans h

end Cuspidal
end Oka.Grauert.Normalize
