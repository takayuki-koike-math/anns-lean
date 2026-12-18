module

public import Oka.QuotientSpacePushout
public import Oka.ClosedQuotientCoherent
public import Oka.SquareSupportJets

/-! Pulling back to the inverse image preserves support properness, coherence and flatness along each relevant fibre. -/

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

abbrev scalarSource := ClosedQuotient.constants T (IdealFamily.pulled u F) d (inverse u F)

variable (D) in
abbrev scalarBase := ClosedQuotient.constants D F c (zeros F)

abbrev moduleOn (M : SheafOfModules.{0} R) :=
  (Ringed.back (total u F a h).σ).obj M

/-- Actual comparison with the sheaf pullback on both sides. -/
abbrev change (q : ℕ) (M : SheafOfModules.{0} R) :=
  pullChange (square u F a b h) d (scalarSource u F d) q M

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
include d hr hm in
theorem coherent_module :
    Coherent (ClosedQuotient.sheaf T (IdealFamily.pulled u F) (inverse u F)) (moduleOn u F a h M) :=
  Ringed.back_coherent (total u F a h).σ d (scalarSource u F d)
    (ClosedQuotient.thick T (IdealFamily.pulled u F) a (h.pulled u)) T hm
    (ClosedQuotient.coherent T (IdealFamily.pulled u F) d a (h.pulled u) hr)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [SecondCountableTopology Y] in
include b d hf in
theorem proper_module : ProperSupport (toBase u F) (moduleOn u F a h M) := by
  let _ := ClosedQuotient.locally_compact D F b h
  exact cartesian_back (square u F a b h) d (scalarSource u F d) T
    (ClosedQuotient.thick T (IdealFamily.pulled u F) a (h.pulled u)) (cartesian u F a b h) hf

include hm in
theorem flat_module (p : zeros F) (m : FlatAlong u M p.val d) :
    FlatAlong (vertical u F a b h) (moduleOn u F a h M) p (scalarSource u F d) := by
  let _ := ClosedQuotient.locally_compact D F b h
  let _ := ClosedQuotient.locally_compact T (IdealFamily.pulled u F) a (h.pulled u)
  let r := (total u F a h).σ
  let T' := ClosedQuotient.thick T (IdealFamily.pulled u F) a (h.pulled u)
  exact flat_of_tests u (vertical u F a b h) (base D F b h) (square u F a b h)
    (Ringed.unit r M) d (scalarSource u F d) p
    (ClosedQuotient.atlas T (IdealFamily.pulled u F) a (h.pulled u)) (ClosedQuotient.atlas D F b h)
    (Ringed.back_finite r d (scalarSource u F d) T' T hm.1) m (jets u F a b h p).jets
    (fun z => Ringed.unit_tensor r d (scalarSource u F d) z.val M T' T)
end Oka.Grauert.QuotientSpace
