module

public import Oka.SupportEvaluation
public import Oka.PrincipalCancellation

/-! On any infinite compact analytic set the ideals of finite sets realize every excess over the first cohomology dimension of its structure sheaf. -/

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
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (hc : IsCompact Z) (hz : AnalyticSubset A Z)


abbrev K (A : Functions X) (h : E ⊆ Z) := kernel (restrict A h)

omit [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem kernel_support (h : E ⊆ Z) (hc : IsCompact Z) :
    moduleSupport (K A h) ⊆ Z := by
  have e := Principal.support_kernel (restrict A h)
  rwa [quotient_support,hc.isClosed.closure_eq] at e

include a hz in
theorem kernel_finite (h : E ⊆ Z) (he : E.Finite) :
    Coherent A.R (K A h) :=
  kernel_coherent _ (quotient_coherent a hz) (quotient_coherent a (a.analytic_finite he))

include hc hz

theorem rank_formula (h : E ⊆ Z) (he : E.Finite) :
    rankOne a (K A h) + restrictionRank a h =
      rankOne a (QuotientSheaf A Z) + E.ncard := by
  have hf := cartan_serre_support a
    (hc.of_isClosed_subset (support_closed _) (kernel_support (A := A) h hc))
    (kernel_finite a hz h he) 1
  obtain ⟨ht,hr⟩ := points a he
  have e := first_rank a.scalars (row_exact A h)
    (quotient_acyclic a (finite_isolated he) 0) ht hf
  exact e.trans (congrArg (rankOne a (QuotientSheaf A Z) + ·) hr)

theorem every_excess (hi : Z.Infinite) (k : ℕ) :
    ∃ (E : Set X) (_ : E.Finite) (h : E ⊆ Z),
      E.ncard = rankZero a Z + k ∧ rankOne a (K A h) = rankOne a (QuotientSheaf A Z) + k := by
  obtain ⟨F,hF,h,k₀,e⟩ := full_rank a hc hz hi k
  have r := rank_formula a hc hz h hF
  rw [e,k₀] at r
  exact ⟨F,hF,h,k₀,by omega⟩
end Oka.Grauert.SupportedFibres
