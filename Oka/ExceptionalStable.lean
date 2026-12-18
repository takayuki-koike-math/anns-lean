module

public import Oka.ExceptionalStages

/-! For finite support only two finite orders are needed. The same two orders work for all positive degrees with a common finite support bound. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Exceptional
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre ComplexStalk
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) {E : Set Y} {p : Y}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (a : Atlas A) (b : Atlas B) (H : IsStein B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable (hc : (D.map ⊤).comp c = b.scalars)
variable (i : moduleSupport (Parameter.image u M q) ⊆ E) (d : Remmert.Isolated E)

def Computes (M : SheafOfModules.{0} R) (E : Set Y) (k n : ℕ) : Prop :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  Function.Injective (stages u q c a b M E n) ∧
    (stages u q c a b M E n).range = (transition u q c b M E k n).range

def stableEquiv {k n : ℕ} (h : Computes u q c a b M E k n) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q ≃ₗ[ℂ] (transition u q c b M E k n).range :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  (LinearEquiv.ofInjective _ h.1).trans (LinearEquiv.ofEq _ _ h.2)

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem stable_apply {k n : ℕ} (h : Computes u q c a b M E k n) (x : (under M).H q) :
    (stableEquiv u q c a b h x).val = stages u q c a b M E n x := rfl

include a b H hf hM hc

include i in
theorem stable (he : E.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ m : ℕ, ∀ k ≥ m, Computes u q c a b M E k n := by
  have d' := Leray.isolated_of he.isClosed he.isDiscrete
  obtain ⟨r,hr⟩ := common_level u q c a b hf hM hc i he
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨m,hm⟩ := common_range u c a b hf hM he n
  exact ⟨m,fun k hk => ⟨stages_injective u q c a b H hf hM i d' (hr n hn),
    image_equals u q c a b H hf hM i d' (fun p => hm k hk p q)⟩⟩

theorem simultaneous (s : ∀ j : ℕ, 0 < j → moduleSupport (Parameter.image u M j) ⊆ E)
    (he : E.Finite) :
    ∃ r : ℕ, ∀ n ≥ r, ∃ m : ℕ, ∀ k ≥ m, ∀ j : ℕ, 0 < j → Computes u j c a b M E k n := by
  have d' := Leray.isolated_of he.isClosed he.isDiscrete
  obtain ⟨r,hr⟩ := uniform_order u c a b hf hM hc s he
  refine ⟨r,fun n hn => ?_⟩
  obtain ⟨m,hm⟩ := common_range u c a b hf hM he n
  exact ⟨m,fun k hk j hj => ⟨stages_injective u j c a b H hf hM (s j hj) d'
      (fun p => hr n hn p j hj),
    image_equals u j c a b H hf hM (s j hj) d' (fun p => hm k hk p j)⟩⟩
end Oka.Grauert.Exceptional
