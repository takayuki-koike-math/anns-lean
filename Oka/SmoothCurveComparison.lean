module

public import Oka.SmoothCurvePoint
public import Oka.LocalBaseGeneric
public import Oka.LocalFibreRank

/-! Single-degree comparison on curves. This is an equivalence even in the absence of any hypothesis in the next cohomology degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.SmoothCurve
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter ComplexStalk Adic StalkRing StalkModule RingTheory.Sequence Stein.Open Locality LocalAdic RegularSequence LocalBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (M) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable (P : Family D)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
variable (d : ℂ →+* Coeff R ⊤) (k : ∀ x, FlatOver u M d x)
variable (n : ∀ y, (P.equations y).list.length = 1)

include a b hf hM k n

theorem beta_iff :
    Function.Bijective (beta u M q c P a p) ↔
      ∃ j, LocalRank.FreeNear (Parameter.image u M (q+1)) p j :=
  change_iff u M q c p (P.equations p) a b hf hM d (P.only p)
    (P.regular p) (fun x _ => k x) (n p)

theorem comparison_open : IsOpen {y | Function.Bijective (beta u M q c P a y)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y h
  obtain ⟨j,e⟩ := (beta_iff u M q c y P a b hf hM d k n).mp h
  exact (LocalRank.FreeNear.eventually _ _ e).mono fun z hz =>
    (beta_iff u M q c z P a b hf hM d k n).mpr ⟨j,hz⟩

variable (hc : (D.map ⊤).comp c = b.scalars)
include hc

omit [SecondCountableTopology Y] in
theorem size_le :
    LocalRank.size D c (Parameter.image u M q) p ≤ number u M q c P p := by
  have := LocalAdic.finite_level u M q c p (P.equations p) a b hf hM (P.only p) hc 1
  exact LinearMap.finrank_le_finrank_of_injective
    (change_injective u M q c p (P.equations p) a hf hM d (P.only p)
      (P.regular p) (fun x _ => k x) (n p))

theorem equality_iff :
    number u M q c P p = LocalRank.size D c (Parameter.image u M q) p ↔
      Function.Bijective (beta u M q c P a p) := by
  have := LocalAdic.finite_level u M q c p (P.equations p) a b hf hM (P.only p) hc 1
  have : FiniteDimensional ℂ (LocalRank.space D c (Parameter.image u M q) p) :=
    LocalAdic.finite_jet u M q c p (P.equations p) a b hf hM (P.only p) hc 1
  have h := change_injective u M q c p (P.equations p) a hf hM d (P.only p)
    (P.regular p) (fun x _ => k x) (n p)
  refine ⟨fun e => ⟨h,?_⟩,fun t =>
    (LinearEquiv.ofBijective (beta u M q c P a p) t).finrank_eq.symm⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank e.symm).mp h
end Oka.Grauert.SmoothCurve
