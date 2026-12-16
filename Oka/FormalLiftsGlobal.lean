module

public import Oka.FormalLiftsCriterion
public import Oka.FormalLiftsGerms
public import Oka.ExceptionalDecomposition

/-! A class lifts through a coefficient morphism precisely when its restrictions to the infinitesimal fibres lift at every point and every order. No flatness and no compatibility assumptions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.FormalLifts
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic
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

abbrev branch (M : SheafOfModules.{0} R) (n : ℕ) : AbSheaf (Fiber f p) :=
  fibreSheaf u M p (coordinates D b p) n

abbrev arrowOn (n : ℕ) : branch u p b M n ⟶ branch u p b N n :=
  fibre u w p (coordinates D b p) n

def restrict (M : SheafOfModules.{0} R) (n : ℕ) (t : (under M).H q) :
    (branch u p b M n).H q :=
  toLevel u M q c p a b n (Exceptional.sectionGerm u q c M p t)

def LiftsAt (v : (under N).H q) (n : ℕ) : Prop :=
  ∃ x : (branch u p b M n).H q,
    Sheaf.H.map (arrowOn u w p b n) q x = restrict u q c p a b N n v

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem restrict_map (x : (under M).H q) (n : ℕ) :
    restrict u q c p a b N n (Sheaf.H.map (Canonical.mapAb w) q x) =
      Sheaf.H.map (arrowOn u w p b n) q (restrict u q c p a b M n x) := by
  unfold restrict
  rw [← Exceptional.natural]
  exact natural_point u w q c p a b n _

include a b H hf hM hk hN

theorem global_germs (v : (under N).H q) :
    (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
      ∀ y, ∃ x, pushMap u q c y w x = Exceptional.sectionGerm u q c N y v := by
  have d := sections D c (((direct u.σ).rightDerived q).map w) H
    (grauert_on_support u a b hf hM q) (grauert_on_support u a b hk hN q) (Leray.edge u.σ N q v)
  refine ⟨fun ⟨x,hx⟩ y => ⟨Exceptional.sectionGerm u q c M y x,
    (Exceptional.natural u q c w x y).trans (congrArg _ hx)⟩,?_⟩
  intro h
  obtain ⟨s,hs⟩ := d.mpr h
  obtain ⟨x,rfl⟩ := (Leray.bijective q u a b H hf hM).surjective s
  rw [Leray.natural] at hs
  exact ⟨x,(Leray.bijective q u a b H hk hN).injective hs⟩

theorem global_iff (v : (under N).H q) :
    (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
      ∀ y n, LiftsAt u w q c y a b v n :=
  (global_germs u w q c a b H hf hM hk hN v).trans
    (forall_congr' fun y => point_iff u w q c y a b hf hM hk hN _)

theorem unbounded (v : (under N).H q) :
    (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
      ∀ y n, ∃ j ≥ n, LiftsAt u w q c y a b v j :=
  (global_germs u w q c a b H hf hM hk hN v).trans
    (forall_congr' fun y => cofinal u w q c y (coordinates D b y) a b hf hM hk hN
      (coordinates_closed D b y) (maximal_ne_top y D b) _)
end Oka.Grauert.FormalLifts
