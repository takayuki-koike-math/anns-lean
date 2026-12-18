module

public import Oka.AnalyticSetsEquations
public import Oka.AnalyticSetsClosure

/-! Local analytic Nullstellensatz for an arbitrary family defined on a common neighbourhood. One finite choice gives all division tests at the chosen point. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSets
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y}
variable (D : Thickening S B) (b : Atlas B)
variable (c : ℂ →+* Coeff S ⊤) {E F Z L : Set Y} {T : Type}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (hs : Coherent S (SheafOfModules.unit S))

include b in
theorem analytic_zero (f : T → Coeff S ⊤) : AnalyticSubset B (zeroSet D f) := by
  have e : zeroSet D f = ⋂ t, zeroSet D (fun _ : Unit => f t) := by
    ext p
    rw [mem_iInter]
    exact ⟨fun h t _ => h t,fun h t => h t ()⟩
  rw [e]
  exact arbitrary b _ (fun t => analytic D (fun _ : Unit => f t))

variable (hp : p ∈ U) (f : T → Coeff S U)
include hp c hs b

theorem finite_tests :
    ∃ F : Finset T, generated f hp = generated (fun t : F => f t.val) hp ∧
      ∀ g : Coeff S U, Near D p f g ↔ Near D p (fun t : F => f t.val) g := by
  obtain ⟨F,V,i,hv,k⟩ := local_equations D b c f hs hp
  refine ⟨F,k p hv,fun g => ⟨?_,?_⟩⟩
  · intro h
    filter_upwards [h,V.isOpen.mem_nhds hv] with y hy hy' hU he
    apply hy hU
    rw [at_zero,k y hy',← at_zero]
    exact he
  intro h
  filter_upwards [h] with y hy hU he
  exact hy hU (fun t => he t.val)

theorem radical_iff (g : Coeff S U) :
    let _ := StalkRing.ring D p
    germ S hp g ∈ (generated f hp).radical ↔ Near D p f g := by
  let _ := StalkRing.ring D p
  obtain ⟨F,e,t⟩ := finite_tests D b c hs hp f
  rw [e,t]
  exact local_iff D b hp _ g

theorem division (g : Coeff S U) :
    Near D p f g ↔
      ∃ (F : Finset T) (n : ℕ) (_ : 0 < n) (V : Opens Y) (i : V ≤ U), p ∈ V ∧
        ∃ r : F → Coeff S V, (ρ S i g)^n = ∑ j : F, r j * ρ S i (f j.val) := by
  constructor
  · intro h
    obtain ⟨F,_,t⟩ := finite_tests D b c hs hp f
    exact ⟨F,(Nullstellensatz.division D b hp _ g).mp ((t g).mp h)⟩
  rintro ⟨F,h⟩
  have e := (Nullstellensatz.division D b hp (fun j : F => f j.val) g).mpr h
  filter_upwards [e] with y hy hU he
  exact hy hU (fun t => he t.val)
end Oka.Grauert.AnalyticSets
