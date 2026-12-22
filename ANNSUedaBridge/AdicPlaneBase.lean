module

public import ANNSUedaBridge.AdicPlaneRead

/-! # ANNS IV.2.20. Germs of coefficients at arbitrary base points -/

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

theorem translate_base (p : ℂ) : Tendsto (fun q : ℂ => q+p) (𝓝 0) (𝓝 p) := by
  simpa only [id_eq,zero_add] using (continuousAt_id.add_const p).tendsto (x:=(0:ℂ))

theorem base_value (s : Hol A) (h : z ∈ A) : extZero s.val z = s.val ⟨z,h⟩ :=
  ext_eq _ h

def atBase (z : A) : Hol A →+* HolGerm ℂ where
  toFun s := Oka.germAt (extZero s.val) z (represented s z z.property)
  map_zero' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate_base z).eventually (A.isOpen.mem_nhds z.property)] with z hz
    exact base_value (0 : Hol A) hz
  map_one' := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate_base z).eventually (A.isOpen.mem_nhds z.property)] with z hz
    exact base_value (1 : Hol A) hz
  map_add' a b := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate_base z).eventually (A.isOpen.mem_nhds z.property)] with z hz
    exact (base_value (a+b) hz).trans (congrArg₂ (· + ·)
      (base_value a hz) (base_value b hz)).symm
  map_mul' a b := by
    apply Subtype.ext
    apply Germ.coe_eq.mpr
    filter_upwards [(translate_base z).eventually (A.isOpen.mem_nhds z.property)] with z hz
    exact (base_value (a*b) hz).trans (congrArg₂ (· * ·)
      (base_value a hz) (base_value b hz)).symm


theorem base_apply (z : A) (s : Hol A) : Oka.HolGerm.value (atBase z s) = s.val z :=
  (Oka.germAt_value _ _ (represented s z z.property)).trans (ext_eq _ z.property)

theorem at_read (s : Sec A) (z : A) (n : ℕ) :
    atBase z (PowerSeries.coeff n (extract s)) = readings s n z := by
  rw [extract_coeff]
  exact (read_local s n z).choose_spec

theorem at_series (s : Sec A) (z : A) :
    PowerSeries.map (atBase z) (extract s) = expand z (atJet s z) := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map]
  exact at_read s z n

end Cylinder.Plane
end
end ANNS.ChapterIV.JetTopology
