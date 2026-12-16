module

public import Oka.FibreCriterion
public import Oka.RemmertSupport

/-! Restriction from a reduced analytic subspace to a smaller one and its kernel, as coefficient sheaves on the ambient space. -/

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



theorem kills (A : Functions X) (h : E ⊆ Z) :
    (A.ideal Z).ι ≫ quotientMap A E = 0 := by
  ext U s
  change action (quotientMap A E) U.unop s.val = 0
  exact (quotient_zero_iff E _).mpr fun x hx => s.property x (h hx)

def restrict (A : Functions X) (h : E ⊆ Z) :
    QuotientSheaf A Z ⟶ QuotientSheaf A E :=
  cokernel.desc _ _ (kills A h)

theorem quotient_restrict (A : Functions X) (h : E ⊆ Z) :
    quotientMap A Z ≫ restrict A h = quotientMap A E := cokernel.π_desc _ _ _

instance epi_restrict (A : Functions X) (h : E ⊆ Z) : Epi (restrict A h) :=
  epi_of_epi_fac (quotient_restrict A h)

theorem restriction_value (h : E ⊆ Z) (x : U') (hx : x.val ∈ E)
    (s : Sec (QuotientSheaf A Z) U') :
    value x hx (action (restrict A h) _ s) = value x (h hx) s := by
  obtain ⟨W,i,hw,b,hb⟩ := epi_lifts (quotientMap A Z) inferInstance U' s x x.property
  rw [value_of_lift x hx _ i hw b ?_,value_of_lift x (h hx) _ i hw b hb]
  rw [← action_res,← hb,action_comp,quotient_restrict]

abbrev row (A : Functions X) (h : E ⊆ Z) :=
  ShortComplex.mk (kernel.ι (restrict A h)) _ (kernel.condition (restrict A h))

theorem row_exact (A : Functions X) (h : E ⊆ Z) : (row A h).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_kernel _)
    (inferInstanceAs (Mono (kernel.ι (restrict A h)))) (inferInstanceAs (Epi (restrict A h)))

abbrev relativeIdeal (T : Thickening R A) (h : E ⊆ Z) :=
  (Layers.forget T).obj (kernel (restrict A h))

theorem relative_support (T : Thickening R A) (h : E ⊆ Z) (hz : IsClosed Z) :
    moduleSupport (relativeIdeal T h) ⊆ Z := by
  have e := support_le (M := QuotientSheaf A Z) (L := relativeIdeal T h) (by
    intro V i s
    apply Cech.inj (inferInstance : Mono (kernel.ι (restrict A h))) V
    rw [map_zero]
    exact zero_off _ i _)
  rwa [quotient_support,hz.closure_eq] at e

theorem relative_coherent [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    (T : Thickening R A) (a : Atlas A) (h : E ⊆ Z)
    (hz : AnalyticSubset A Z) (he : E.Finite) : Coherent R (relativeIdeal T h) :=
  Layers.restriction T (kernel_coherent _ (quotient_coherent a hz)
    (quotient_coherent a (a.analytic_finite he)))
end Oka.Grauert.SupportedFibres
