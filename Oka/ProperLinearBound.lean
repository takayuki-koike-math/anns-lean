module

public import Oka.ProperLinearSupport

/-! A uniform local cohomological dimension bound for the inverse-image sheaves on fibres. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProperBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan ComplexStalk StalkModule Parameter Serre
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
variable (hf : IsProperMap f) (hM : Coherent R M)

omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] in
theorem support_unit (M : SheafOfModules.{0} R) :
    moduleSupport M ⊆ moduleSupport (SheafOfModules.unit R) := by
  apply support_le
  intro U i s
  have e : (1 : Coeff R U) = 0 := zero_off (SheafOfModules.unit R) i (1 : Coeff R U)
  rw [← one_smul (Coeff R U) s,e,zero_smul]

include u c a b hf

theorem bounded :
    ∃ (V : Opens Y) (m : ℕ), p ∈ V ∧
      ∀ {M : SheafOfModules.{0} R}, Coherent R M → ∀ y ∈ V, ∀ q ≥ m,
        Subsingleton (target f y M q) := by
  obtain ⟨V,m,i,t⟩ := grauert_support_vanishing u a b
    (properSupport_of_proper hf (SheafOfModules.unit R)) p
  refine ⟨V,m,i,?_⟩
  intro M hM y hy q hq
  exact (zero_iff u q c y a b hf hM).mpr (ZeroOn.le_off (t (support_unit M) hM q hq) hy)

theorem on_compact {K : Set Y} (k : IsCompact K) :
    ∃ m : ℕ, ∀ {M : SheafOfModules.{0} R}, Coherent R M → ∀ y ∈ K, ∀ q ≥ m,
      Subsingleton (target f y M q) := by
  choose V m hv t using fun y => bounded u c y a b hf
  obtain ⟨s,hs⟩ := k.elim_finite_subcover (fun y => (V y : Set Y)) (fun y => (V y).isOpen)
    (fun y _ => mem_iUnion.mpr ⟨y,hv y⟩)
  refine ⟨s.sup m,?_⟩
  intro M hM y hy q hq
  obtain ⟨p,hp,e⟩ := mem_iUnion₂.mp (hs hy)
  exact t p hM y e q ((Finset.le_sup hp).trans hq)
end Oka.Grauert.ProperBase
