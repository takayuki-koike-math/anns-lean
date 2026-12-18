module

public import Oka.FormalComparisonDefectImage

/-! For an isolated obstruction support over a Stein base, the global cokernel is the product of the inverse limits of finite-order cokernels. Its coordinates are the actual restrictions modulo level images. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalComparison
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic FormalLifts Serre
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
variable (hc : (D.map ⊤).comp c = b.scalars)
variable {F : Set Y} (i : locus u w q ⊆ F) (d : Remmert.Isolated F)

def localDefect (a : Atlas A) (b : Atlas B) (hf : ProperSupport f M) (hM : Coherent R M)
    (hk : ProperSupport f N) (hN : Coherent R N)
    (hd : FiniteDimensional ℂ (G c (obstruction u w q) p)) :
    G c (obstruction u w q) p ≃ₗ[ℂ] defects u w q c p (coordinates D b p) :=
  (LinearEquiv.ofBijective _ (Exceptional.complete c (obstruction u w q) p D b
    (FormalLifts.coherent u w q a b hf hM hk hN).1 hd)).trans
      (obstructionEquiv u w q c p _ a b hf hM hk hN (coordinates_closed D b p))

def stalks (a : Atlas A) (b : Atlas B) (H : IsStein B)
    (hf : ProperSupport f M) (hM : Coherent R M) (hk : ProperSupport f N) (hN : Coherent R N)
    (i : locus u w q ⊆ F) (d : Remmert.Isolated F) :
    ↥(quotientSpace u w q c) ≃ₗ[ℂ] ((y : F) → G c (obstruction u w q) y.val) :=
  let _ := sectionsModule c (obstruction u w q)
  (FormalLifts.quotientEquiv u w q c a b H hf hM hk hN).trans (Exceptional.sections c i d)

def globalEquiv (a : Atlas A) (b : Atlas B) (H : IsStein B)
    (hf : ProperSupport f M) (hM : Coherent R M) (hk : ProperSupport f N) (hN : Coherent R N)
    (hc : (D.map ⊤).comp c = b.scalars) (i : locus u w q ⊆ F) (d : Remmert.Isolated F) :
    ↥(quotientSpace u w q c) ≃ₗ[ℂ]
      ((y : F) → defects u w q c y.val (coordinates D b y.val)) :=
  (stalks u w q c a b H hf hM hk hN i d).trans
    (LinearEquiv.piCongrRight fun y =>
      localDefect u w q c y.val a b hf hM hk hN
        (finite_obstruction u w q c y.val a b hf hM hk hN hc i d))

def globalClass (v : (under N).H q) : quotientSpace u w q c :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  (linearMap ((pull u.σ ⊤).comp c) q w).range.mkQ v

include a b H hf hM hk hN i d

theorem stalks_apply (v : (under N).H q) (y : F) :
    stalks u w q c a b H hf hM hk hN i d (globalClass u w q c v) y =
    FormalLifts.projection u w q c y.val (Exceptional.sectionGerm u q c N y.val v) := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  let _ := complexModule ((pull u.σ ⊤).comp c) N q
  let _ := sectionsModule c (obstruction u w q)
  have e : FormalLifts.quotientEquiv u w q c a b H hf hM hk hN (globalClass u w q c v) =
      detect u w q c v := by
    exact quotientIso_mk (linearMap ((pull u.σ ⊤).comp c) q w) (FormalLifts.detect u w q c)
      (fun z => detect_zero u w q c a b H hf hM hk hN z)
      (detect_onto u w q c a b H hf hM hk hN) v
  rw [stalks,LinearEquiv.trans_apply,e]
  exact (morph_germ c (cokernel.π (derivedMap u w q)) (p := y.val) trivial
    (Leray.edge u.σ N q v)).symm

include hc in
theorem global_apply (v : (under N).H q) (y : F) (n : ℕ) :
    (globalEquiv u w q c a b H hf hM hk hN hc i d (globalClass u w q c v) y).val n =
      project u w q c y.val (coordinates D b y.val) n (FormalLifts.restrict u q c y.val a b N n v) := by
  change (localDefect u w q c y.val a b hf hM hk hN
    (finite_obstruction u w q c y.val a b hf hM hk hN hc i d)
    (stalks u w q c a b H hf hM hk hN i d (globalClass u w q c v) y)).val n = _
  rw [stalks_apply]
  exact obstruction_into u w q c y.val _ a b hf hM hk hN (coordinates_closed D b y.val) _ n
end Oka.Grauert.FormalComparison
