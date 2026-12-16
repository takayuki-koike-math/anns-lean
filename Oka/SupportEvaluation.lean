module

public import Oka.SupportQuotientMap
public import Oka.FiniteEvaluations
public import Oka.FirstBoundaryRank
public import Oka.SerreSupport

/-! Evaluation on a well-chosen finite subset has rank equal to the full space of sections on the compact analytic support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SupportedFibres
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Remmert Fibres
variable {Z E : Set X} {U' W' : Opens X}

open Serre
variable (a : Atlas A)


abbrev rankZero (Z : Set X) : ℕ :=
  let _ := sectionsModule a.scalars (QuotientSheaf A Z)
  Module.finrank ℂ (Sec (QuotientSheaf A Z) ⊤)

abbrev rankOne (K : SheafOfModules.{0} A.R) : ℕ :=
  let _ := complexModule a.scalars K 1
  Module.finrank ℂ ((under K).H 1)

abbrev restrictionRank (h : E ⊆ Z) : ℕ :=
  let _ := sectionsModule a.scalars (QuotientSheaf A Z)
  let _ := sectionsModule a.scalars (QuotientSheaf A E)
  Module.finrank ℂ (Serre.global a.scalars (restrict A h)).range

theorem evaluation_injective (Z : Set X) : Function.Injective (quotientValues a Z) := by
  intro x y he
  exact values_ext x y fun t ht => congrFun he ⟨t.val,ht⟩

theorem points [T2Space X] (he : E.Finite) :
    let _ := sectionsModule a.scalars (QuotientSheaf A E)
    FiniteDimensional ℂ (Sec (QuotientSheaf A E) ⊤) ∧ rankZero a E = E.ncard := by
  let _ := sectionsModule a.scalars (QuotientSheaf A E)
  let _ := he.fintype
  let e := quotientEquiv a (finite_isolated he)
  exact ⟨Module.Finite.of_surjective _ e.symm.surjective,
    e.finrank_eq.trans ((Module.finrank_pi ℂ).trans
      (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq E)))⟩

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]

theorem compact_sections (hc : IsCompact Z) (hz : AnalyticSubset A Z) :
    let _ := sectionsModule a.scalars (QuotientSheaf A Z)
    FiniteDimensional ℂ (Sec (QuotientSheaf A Z) ⊤) := by
  let _ := sectionsModule a.scalars (QuotientSheaf A Z)
  let _ := complexModule a.scalars (QuotientSheaf A Z) 0
  have h : IsCompact (moduleSupport (QuotientSheaf A Z)) := by
    rw [quotient_support,hc.isClosed.closure_eq]
    exact hc
  have := cartan_serre_support a h (quotient_coherent a hz) 0
  exact Module.Finite.of_surjective _ (zeroEquiv a.scalars (QuotientSheaf A Z)).symm.surjective

theorem full_rank (hc : IsCompact Z) (hz : AnalyticSubset A Z) (hi : Z.Infinite) (k : ℕ) :
    ∃ (E : Set X) (_ : E.Finite) (h : E ⊆ Z), E.ncard = rankZero a Z + k ∧
      restrictionRank a h = rankZero a Z := by
  let _ := sectionsModule a.scalars (QuotientSheaf A Z)
  have := compact_sections a hc hz
  obtain ⟨F,hF,hZ,hk,hm⟩ := sample_more _ (evaluation_injective a Z) hi k
  let _ := sectionsModule a.scalars (QuotientSheaf A F)
  refine ⟨F,hF,hZ,hk,LinearMap.finrank_range_of_inj ?_⟩
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  apply hm
  intro x hx
  change value ⟨x.val,trivial⟩ x.property v = 0
  change action (restrict A hZ) ⊤ v = 0 at hv
  rw [← restriction_value hZ _ hx,hv,value_zero]
end Oka.Grauert.SupportedFibres
