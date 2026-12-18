module

public import Oka.JetInterpolationHigherMap
public import Oka.FormalLiftsCodimension

/-! The finite conditions on the image of H^q(w) at distinct points are independent. They can even be prescribed at every point of a closed discrete set, with the order depending on the point. -/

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

abbrev localConditions (F : Set Y) (n : F → ℕ) :=
  ∀ y : F, (pointClass u w q c y.val a b (n y)).range

def test (F : Set Y) (n : F → ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    (under N).H q →ₗ[ℂ] localConditions u w q c a b F n :=
  restriction u q c (M := N) (F := F) (fun y => pointClass u w q c y.val a b (n y))

section
omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y]
theorem class_finite_order (p : Y) (n : ℕ) (v : E u q c p N)
    (h : v ∈ power D c (Parameter.image u N q) p n) :
    pointClass u w q c p a b n v = 0 := by
  have e := LinearMap.mem_ker.mp
    (filtration_le u N q c p _ a (coordinates_closed D b p) n h)
  exact (class_zero u w q c p _ a (coordinates_closed D b p) n v).mpr ⟨0,(map_zero _).trans e.symm⟩

theorem test_apply (x : (under N).H q) (y : F) :
    (test u w q c a b F n x y).val =
      project u w q c y.val (coordinates D b y.val) (n y) (FormalLifts.restrict u q c y.val a b N (n y) x) := rfl

theorem test_ker (G : Finset Y) (k : ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    (test u w q c a b (G : Set Y) (fun _ => k)).ker = globalKernel u w q c a b (G,k) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  apply Submodule.ext
  intro v
  apply Iff.trans _ (global_mem u w q c a b (G,k) v).symm
  rw [LinearMap.mem_ker]
  constructor
  · intro h y
    apply (project_iff u w q c y.val (coordinates D b y.val) k _).mp
    exact congrArg Subtype.val (congrFun h y)
  · intro h
    exact funext fun y => Subtype.ext
      ((project_iff u w q c y.val (coordinates D b y.val) k _).mpr (h y))
end

include H a b hk hN d
theorem test_surjective :
    let _ := complexModule ((pull u.σ ⊤).comp c) N q
    Function.Surjective (test u w q c a b F n) :=
  restriction_onto u q c (M := N) a b H hk hN d
    (fun y => pointClass u w q c y.val a b (n y))
    (fun y => ⟨n y,class_finite_order u w q c a b y.val (n y)⟩)
end Oka.Grauert.JetInterpolation
