module

public import Oka.TraceFamilySupport

/-! Uniform cohomological dimension for coherent coefficients with prescribed support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk ProperBase StalkModule Parameter Serre
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)

include u c a b hf

theorem bounded :
    ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧
      ∀ {N : SheafOfModules.{0} R}, moduleSupport N ⊆ moduleSupport M → Coherent R N →
        ∀ y ∈ V, ∀ q ≥ m, Subsingleton (target f y N q) := by
  obtain ⟨V,m,i,t⟩ := grauert_support_vanishing u a b hf p
  refine ⟨V,m,i,?_⟩
  intro N j hN y hy q hq
  exact (zero_iff u q c y a b (Godement.proper_subset hf j) hN).mpr
    (ZeroOn.le_off (t j hN q hq) hy)

theorem on_compact {K : Set Y} (k : IsCompact K) :
    ∃ m : ℕ, ∀ {N : SheafOfModules.{0} R}, moduleSupport N ⊆ moduleSupport M →
      Coherent R N → ∀ y ∈ K, ∀ q ≥ m, Subsingleton (target f y N q) := by
  choose V m hv t using fun y => bounded u c y a b hf
  obtain ⟨s,hs⟩ := k.elim_finite_subcover (fun y => (V y : Set Y)) (fun y => (V y).isOpen)
    (fun y _ => mem_iUnion.mpr ⟨y,hv y⟩)
  refine ⟨s.sup m,?_⟩
  intro N j hN y hy q hq
  obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp (hs hy)
  exact t p j hN y e q ((Finset.le_sup hp).trans hq)
end Oka.Grauert.TraceFamily
