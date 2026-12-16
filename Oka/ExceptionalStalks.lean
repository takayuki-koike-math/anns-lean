module

public import Oka.ExceptionalSections
public import Oka.StalkOpenEquiv
public import Oka.SerreSupport

/-! Finite-dimensional stalks of a coherent sheaf with locally isolated support, and an exact length sum when the support is finite. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {U V : Opens Y} {E L : Set Y} {p : Y}

open Locality

variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (D : Thickening S B) (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)
variable (hM : Coherent S M)

include hc hM

theorem point_finite (h : PointSupported p M) :
    FiniteDimensional ℂ (G c M p) := by
  let _ := sectionsModule c M
  let _ := complexModule c M 0
  have := cartan_serre_support_thickening D b c hc
    ((finite_singleton p).subset h).isCompact hM 0
  let e := (zeroEquiv c M).symm.trans (sectionsEquiv c h)
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem finite (p : Y) (h : ∀ᶠ y in 𝓝 p, y ∈ moduleSupport M → y = p) :
    FiniteDimensional ℂ (G c M p) := by
  obtain ⟨V,i,ho,hp⟩ := mem_nhds_iff.mp h
  let U : Opens Y := ⟨V,ho⟩
  let x : U := ⟨p,hp⟩
  let _ := U.isOpen.locallyCompactSpace
  have hx : PointSupported x (Open.restrict U M) :=
    fun y hy => Subtype.ext (i y.property (support_restrict M U hy))
  have := point_finite (subScalars U c) (openThick D U) (sub_atlas b U)
    (subScalars_map U b c hc) (Open.coherent U hM) hx
  let e := StalkModule.fromOpen c M U x
  exact Module.Finite.of_surjective e.toLinearMap e.surjective

theorem length_sum (h : moduleSupport M ⊆ E) (he : E.Finite) :
    let _ := sectionsModule c M
    let _ := he.fintype
    Module.finrank ℂ (Sec M ⊤) = ∑ p : E, Module.finrank ℂ (G c M p.val) := by
  let _ := sectionsModule c M
  let _ := he.fintype
  have f (p : E) : FiniteDimensional ℂ (G c M p.val) :=
    finite c D b hc hM p.val ((Leray.isolated_of he.isClosed he.isDiscrete p.val).mono fun _ e k => e (h k))
  exact (sections c h (Leray.isolated_of he.isClosed he.isDiscrete)).finrank_eq.trans (Module.finrank_pi_fintype ℂ)
end Oka.Grauert.Exceptional
