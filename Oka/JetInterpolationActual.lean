module

public import Oka.JetInterpolationLeray

/-! Realization of prescribed finite parts of formal lifts. The global lifting hypothesis may be checked on the infinitesimal fibres outside the interpolation set. -/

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

abbrev target (M : SheafOfModules.{0} R) (v : (under M).H q)
    (y : F) : compatible u M q c y.val (P y) :=
  onFibre u M q c y.val (P y) a (hp y) (toCompletion u M q c y.val (J y)
    (Exceptional.sectionGerm u q c M y.val v))

include a b H hf hM hk hN d hJ hp

theorem solution_families (s : (under N).H q) (hs : ∃ t, Sheaf.H.map (Canonical.mapAb w) q t = s)
    (v : ∀ y : F, compatible u M q c y.val (P y))
    (h : ∀ y, system u w q c y.val (P y) (v y) = target u q c a J P hp N s y) :
    ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = s ∧ ∀ y : F,
      (target u q c a J P hp M x y).val (n y) = (v y).val (n y) := by
  let z (y : F) := (fibreEquiv u M q c y.val (P y) a b hf hM (hp y)).symm (v y)
  have hz (y : F) : onFibre u M q c y.val (P y) a (hp y) (z y) = v y :=
    (fibreEquiv u M q c y.val (P y) a b hf hM (hp y)).apply_symm_apply _
  have e (y : F) : onMap u w q c y.val (J y) (z y) =
      toCompletion u N q c y.val (J y) (Exceptional.sectionGerm u q c N y.val s) := by
    apply (fibre_formal_functions u N q c y.val (P y) a b hk hN (hp y)).injective
    rw [FormalComparison.natural,hz,h]
  obtain ⟨x,hx,hv⟩ := equation_classes u w q c a b H hf hM hk hN d J hJ n s hs z e
  refine ⟨x,hx,fun y => ?_⟩
  rw [target,onFibre_into,← hz y,on_rep u M q c y.val (P y) a (hp y) (hv y)]

theorem solve (hi : ∀ y, J y ≠ ⊤) (s : (under N).H q)
    (v : ∀ y : F, compatible u M q c y.val (P y))
    (h : ∀ y, system u w q c y.val (P y) (v y) = target u q c a J P hp N s y)
    (o : ∀ y ∉ F, ∀ j, LiftsAt u w q c y a b s j) :
    ∃ x, Sheaf.H.map (Canonical.mapAb w) q x = s ∧ ∀ y : F,
      (target u q c a J P hp M x y).val (n y) = (v y).val (n y) := by
  refine solution_families u w q c a b H hf hM hk hN d J hJ P hp n s ?_ v h
  apply (global_germs u w q c a b H hf hM hk hN s).mpr
  intro p
  by_cases e : p ∈ F
  · let y : F := ⟨p,e⟩
    apply (FormalLifts.local_iff u w q c y.val (P y) a b hf hM hk hN (hp y) (hi y) _).mpr
    intro j
    refine ⟨(v y).val j,?_⟩
    exact (congrArg (fun x : compatible u N q c y.val (P y) => x.val j) (h y)).trans
      (onFibre_into u N q c y.val (P y) a (hp y) _ j)
  exact (point_iff u w q c p a b hf hM hk hN _).mpr (o p e)
end Oka.Grauert.JetInterpolation
