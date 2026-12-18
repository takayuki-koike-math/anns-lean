module

public import Oka.FormalLiftsGlobal
public import Oka.FormalLiftsIdeal

/-! Intrinsic lifting criterion at any proper ideal of the local ring. The chosen generators need not cut out an isolated point. -/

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
variable {I : Ideal (stalk S p)} (P : Equations S p I)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hk : ProperSupport f N) (hN : Coherent R N)
variable (hp : P.closedAt D)

def LocalTest (v : E u q c p N) (n : ℕ) : Prop :=
  Modulo (openLift u P.U) (cut (f := f) w P.U) q (subScalars P.U c) P.x P.list
    (germOpen u N q c p P v) n

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem image_iff (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔
    ∃ x, pushMap (openLift u P.U) q (subScalars P.U c) P.x (cut (f := f) w P.U) x =
      germOpen u N q c p P v := by
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,(germ_open u w q c p P x).symm⟩
  · rintro ⟨x,hx⟩
    obtain ⟨z,rfl⟩ := (germOpen u M q c p P).surjective x
    exact ⟨z,(germOpen u N q c p P).injective ((germ_open u w q c p P z).trans hx)⟩

include a b hf hM hk hN

theorem local_ideal (hi : I ≤ maximal D p) (v : E u q c p N) :
    (∃ x, pushMap u q c p w x = v) ↔
      ∀ n : ℕ, ∃ j ≥ n, LocalTest u w q c p P v j := by
  let _ := P.U.isOpen.locallyCompactSpace
  let _ := (pre f P.U).isOpen.locallyCompactSpace
  rw [image_iff u w q c p P]
  exact ideal_iff (openLift u P.U) (cut (f := f) w P.U) q (subScalars P.U c) P.x P.list
    (sub_atlas a (pre f P.U)) (sub_atlas b P.U)
    (hf.restrict P.U) (Open.coherent _ hM) (hk.restrict P.U) (Open.coherent _ hN)
    ((P.vanishes_iff D).mpr hi) _

include H in
theorem global_ideals (J : ∀ y : Y, Ideal (stalk S y)) (L : ∀ y, Equations S y (J y))
    (h : ∀ y, J y ≤ maximal D y) (v : (under N).H q) :
    (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔ ∀ y n, ∃ j ≥ n,
      LocalTest u w q c y (L y) (Exceptional.sectionGerm u q c N y v) j :=
  (global_germs u w q c a b H hf hM hk hN v).trans
    (forall_congr' fun y => local_ideal u w q c y (L y) a b hf hM hk hN (h y) _)
end Oka.Grauert.FormalLifts
