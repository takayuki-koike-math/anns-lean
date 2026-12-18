module

public import Oka.FormalLiftsEssential
public import Oka.FormalLiftsUniform

/-! Characterization of the finite sets that give uniform lifting tests, for an arbitrary family of cohomological degrees. -/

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
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b H hf hM hk hN hc

theorem minimal (F : Finset Y) (Q : ℕ → Prop) :
    (∃ r : ℕ, ∀ n ≥ r, ∀ j, Q j → ∀ v : (under N).H j,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) j x = v) ↔
        ∀ y : F, LiftsAt u w j c y.val a b v n) ↔
      ∀ j, Q j → locus u w j ⊆ (F : Set Y) := by
  constructor
  · rintro ⟨r,e⟩ j hj
    exact necessary u w j c a b H hf hM hk hN hc F r (e r le_rfl j hj)
  · intro i
    exact uniform u w c a b H hf hM hk hN hc i F.finite_toSet

theorem minimal_one (F : Finset Y) :
    (∃ n : ℕ, ∀ v : (under N).H q,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) q x = v) ↔
        ∀ y : F, LiftsAt u w q c y.val a b v n) ↔ locus u w q ⊆ (F : Set Y) := by
  refine ⟨fun ⟨n,h⟩ => necessary u w q c a b H hf hM hk hN hc F n h,fun h => ?_⟩
  obtain ⟨r,e⟩ := (minimal u w c a b H hf hM hk hN hc F (fun j => j = q)).mpr
    (fun j hj => hj.symm ▸ h)
  exact ⟨r,e r le_rfl q rfl⟩
end Oka.Grauert.FormalLifts
