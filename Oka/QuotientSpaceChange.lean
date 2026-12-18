module

public import Oka.QuotientSpaceModules
public import Oka.SquareSupportApplications

/-! Cohomology and base change along the constructed analytic quotient. The ambient map need only be proper on the original support. -/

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

variable (q : ℕ)
include hr hs hf hm c

theorem base_change (m : ∀ p : zeros F, FlatAlong u M p.val d)
    (s : ∀ p : zeros F, Good u q p.val d M) :
    IsIso (change u F a b h d q M) := by
  let _ := ClosedQuotient.locally_compact D F b h
  let _ := ClosedQuotient.locally_compact T (IdealFamily.pulled u F) a (h.pulled u)
  exact supported_quotient u (vertical u F a b h) (base D F b h) (square u F a b h)
    d (scalarSource u F d) c (scalarBase D F c) (ClosedQuotient.atlas D F b h)
    q hf (ClosedQuotient.atlas T (IdealFamily.pulled u F) a (h.pulled u))
    (ClosedQuotient.coherent D F c b h hs) a b hm hs m
    (ClosedQuotient.coherent T (IdealFamily.pulled u F) d a (h.pulled u) hr)
    (cartesian u F a b h) (quotientRings u F a b h) s

theorem constant (hc : (D.map ⊤).comp c = b.scalars)
    (flat : ∀ x, FlatOver u M d x) (hD : ∀ V, Function.Injective (D.map V))
    (e : ∀ p : zeros F, ∀ᶠ y in 𝓝 p.val,
      ClosedFibre.h u M c d q y = ClosedFibre.h u M c d q p.val) :
    IsIso (change u F a b h d q M) :=
  base_change u F a b h d c hr hs hf hm q (fun _ x _ => flat x)
    (fun p => ((ClosedFibre.adjacent u c d a b hf hm hc flat hs hD q p.val).mp (e p)).1)
end Oka.Grauert.QuotientSpace
