module

public import Oka.JetInterpolationActual
public import Oka.LocalFiniteTest

/-! The tuples realized by global classes on an arbitrary closed discrete family of infinitesimal fibres are exactly the tuples that lift to compatible classes at each individual point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.JetInterpolation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre FormalLifts FormalComparison
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (w : M ⟶ N) (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable {F : Set Y} (d : Remmert.Isolated F)
variable (J : ∀ y : F, Ideal (stalk S y.val)) (hJ : ∀ y, Locality.AtPoint D y.val (J y))
variable (P : ∀ y, Equations S y.val (J y)) (hp : ∀ y, (P y).closedAt D)
variable (n : F → ℕ)

abbrev data (M : SheafOfModules.{0} R) (F : Set Y) (n : F → ℕ) :=
  (y : F) → ↥(cohomology u M q c y.val (coordinates D b y.val) (n y))

def evaluationMap (M : SheafOfModules.{0} R) (F : Set Y) (n : F → ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q →ₗ[ℂ] data u q c b M F n :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  LinearMap.pi (fun y => (toLevel u M q c y.val a b (n y)).comp (Exceptional.sectionGerm u q c M y.val))

include a b H hf hM d

theorem point_families (v : ∀ y : F, pointSystem u M q c y.val b) :
    ∃ x : (under M).H q, ∀ y : F, FormalLifts.restrict u q c y.val a b M (n y) x =
      (v y).val (n y) :=
  families u q c a b H hf hM d (fun y => maximal D y.val)
    (fun y => Locality.maximal_atPoint D y.val) (fun y => coordinates D b y.val)
    (fun y => coordinates_closed D b y.val) n v

theorem range_iff (z : data u q c b M F n) :
    (∃ x, evaluationMap u q c a b M F n x = z) ↔
      ∀ y : F, ∃ v : pointSystem u M q c y.val b, v.val (n y) = z y := by
  constructor
  · rintro ⟨x,rfl⟩ y
    exact ⟨onFibre u M q c y.val _ a (coordinates_closed D b y.val)
      (toCompletion u M q c y.val _ (Exceptional.sectionGerm u q c M y.val x)),
      onFibre_into u M q c y.val _ a (coordinates_closed D b y.val) _ _⟩
  · intro h
    choose v hv using h
    obtain ⟨x,hx⟩ := point_families u q c a b H hf hM d n v
    exact ⟨x,funext fun y => (hx y).trans (hv y)⟩

theorem by_germs (z : data u q c b M F n) :
    (∃ x, evaluationMap u q c a b M F n x = z) ↔
      ∀ y : F, z y ∈ (toLevel u M q c y.val a b (n y)).range :=
  (range_iff u q c a b H hf hM d n z).trans (forall_congr' fun y =>
    LocalAdic.all_orders u M q c y.val _ a (coordinates_closed D b y.val) b hf hM (n y) _)

theorem upper (h : ∀ y : F, CohomologicalDimension.relative M y.val a hf ≤ q) :
    Function.Surjective (evaluationMap u q c a b M F n) := by
  intro z
  apply (by_germs u q c a b H hf hM d n z).mpr
  exact fun y => LocalAdic.top_lift u M q c y.val _ a b hf (coordinates_closed D b y.val)
    le_rfl ((CohomologicalDimension.relative_le u M q y.val a b hf).mp (h y)) hM (n y) _
end Oka.Grauert.JetInterpolation
