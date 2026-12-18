module

public import Oka.JetInterpolationFit
public import Oka.JetInterpolationNecessary

/-! The least set of points needed even with simultaneous prescription of the finite parts of the lifts, for any specified degrees. -/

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
variable (hc : (D.map ⊤).comp c = b.scalars)

include a b H hf hM hk hN d hc

theorem minimal (Q : ℕ → Prop) :
    (∃ r : F → ℕ, ∀ k ≥ r, ∀ j, Q j → ∀ s : (under N).H j,
      (∃ x, Sheaf.H.map (Canonical.mapAb w) j x = s) ↔
        ∀ y : F, LiftsAt u w j c y.val a b s (k y)) ↔
    ∀ j, Q j → locus u w j ⊆ F := by
  refine ⟨fun ⟨r,e⟩ j hj => ?_,discrete_test u w c a b H hf hM hk hN d hc⟩
  exact necessary u w j c a b H hf hM hk hN d r (fun t => (e r le_rfl j hj t).mpr)

theorem prescribed_iff (Q : ℕ → Prop) :
    (∃ k : F → ℕ, ∃ le : n ≤ k, Matches u w c a b F n k le Q) ↔
      ∀ j, Q j → locus u w j ⊆ F := by
  constructor
  · rintro ⟨k,le,t⟩ j hj
    apply necessary u w j c a b H hf hM hk hN d k
    intro s h
    unfold LiftsAt at h
    choose z hz using h
    obtain ⟨x,hx,_⟩ := t j hj s z hz
    exact ⟨x,hx⟩
  intro i
  obtain ⟨r,hr,e⟩ := fit u w c a b H hf hM hk hN d n hc i
  exact ⟨r,hr,e r le_rfl hr⟩

omit hk in
theorem epimorphism [Epi w] (i : Exceptional.bad f (kernel w) ⊆ F) :
    ∃ r : F → ℕ, n ≤ r ∧ ∀ k ≥ r, ∀ le : n ≤ k,
      Matches u w c a b F n k le (fun _ => True) :=
  fit u w c a b H hf hM (hf.mono (Parameter.epi_support M w)) hN d n hc
    (fun j _ => (kernel_bad u w j c a b hf hM hN).trans i)
end Oka.Grauert.JetInterpolation
