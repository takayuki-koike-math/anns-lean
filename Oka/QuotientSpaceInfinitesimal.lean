module

public import Oka.QuotientSpaceChange

/-! Analytic base change to all positive order neighbourhoods of a closed ideal family. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.QuotientSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence IdealFamily Cartan BaseSquare TraceChange
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {A : Functions X} {B : Functions Y}
variable {T : Thickening R A} {D : Thickening S B}
variable {f : TopCat.of X ⟶ TopCat.of Y} {g : Grauert.Map A B f}
variable (u : Layers.Lift T D g) (F : Ideals S)
variable (a : Atlas A) (b : Atlas B) (h : Local F)
variable (d : ℂ →+* Coeff R ⊤) (c : ℂ →+* Coeff S ⊤)
variable {M : SheafOfModules.{0} R}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hr : Coherent R (SheafOfModules.unit R)) (hs : Coherent S (SheafOfModules.unit S))
variable (hf : ProperSupport f M) (hm : Coherent R M)

variable (n q : ℕ)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem inverse_pow (hn : 0 < n) : inverse u (power D F n) = inverse u F := by
  rw [inverse,pulled_power,zeros_power T _ hn]

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem power_kernel (z : inverse u (power D F n)) :
    RingHom.ker (pullAt (total u (power D F n) a (h.pow D n)) z) =
      power T (IdealFamily.pulled u F) n z.val := by
  rw [total,ClosedQuotient.pull_kernel]
  exact congrFun (pulled_power u F n) z.val

include hr hs hf hm c
theorem powers (m : ∀ p : zeros F, FlatAlong u M p.val d)
    (s : ∀ p : zeros F, Good u q p.val d M) (hn : 0 < n) :
    IsIso (change u (power D F n) a b (h.pow D n) d q M) := by
  have z (p : zeros (power D F n)) : p.val ∈ zeros F :=
    (zeros_power D F hn).le p.property
  exact base_change u (power D F n) a b (h.pow D n) d c hr hs hf hm q
    (fun p => m ⟨p.val,z p⟩) (fun p => s ⟨p.val,z p⟩)
end Oka.Grauert.QuotientSpace
