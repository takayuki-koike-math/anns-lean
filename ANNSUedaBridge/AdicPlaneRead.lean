module

public import ANNSUedaBridge.AdicPlaneLocal

/-! # ANNS IV.2.20. Recovering holomorphic coefficients on one open set -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace Cylinder.Plane
open FormalPrinciple.Change

open Oka (HolGerm)
variable {U V : Opens E} {p : E}

open Tower
open Oka.Preparation
variable {z : ℂ} {f : E → ℂ}

variable {A B : Opens ℂ}

open CommonDomain

def readFn (s : Sec A) (n : ℕ) (u : A) : ℂ := Oka.HolGerm.value (readings s n u)

theorem read_local (s : Sec A) (n : ℕ) (x : A) :
    ∃ a : AnalyticAt ℂ (extZero (readFn s n)) x.val,
      Oka.germAt (extZero (readFn s n)) x.val a = readings s n x := by
  obtain ⟨g,r⟩ := local_read s n x
  obtain ⟨a,m⟩ := r.self_of_nhds
  have e : g =ᶠ[𝓝 x.val] extZero (readFn s n) := by
    filter_upwards [r,A.isOpen.mem_nhds x.property] with t ht h
    obtain ⟨b,bt⟩ := ht
    rw [ext_eq _ h,readFn,bt h,Oka.germAt_value]
  exact ⟨a.congr e,(Oka.germAt_congr _ a e.symm).trans (m x.property).symm⟩

def readHol (s : Sec A) (n : ℕ) : Hol A :=
  ⟨readFn s n,fun t ht => (read_local s n ⟨t,ht⟩).choose⟩

def extract (s : Sec A) : PowerSeries (Hol A) := PowerSeries.mk (readHol s)

theorem extract_coeff (s : Sec A) (n : ℕ) : PowerSeries.coeff n (extract s) = readHol s n :=
  PowerSeries.coeff_mk _ _

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
