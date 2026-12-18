module

public import Oka.ExceptionalOrder

/-! The global comparison maps at a fixed order. Membership in their images is equivalent to membership at each stalk separately. -/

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

abbrev family (M : SheafOfModules.{0} R) (E : Set Y) (n : ℕ) :=
  (p : E) → level u q c b M p.val n

def stages (M : SheafOfModules.{0} R) (E : Set Y) (n : ℕ) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (under M).H q →ₗ[ℂ] family u q c b M E n :=
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  LinearMap.pi (fun p => (LocalAdic.toLevel u M q c p.val a b n).comp (sectionGerm u q c M p.val))

def transition (M : SheafOfModules.{0} R) (E : Set Y) (k n : ℕ) :
    family u q c b M E (k+n) →ₗ[ℂ] family u q c b M E n :=
  LinearMap.pi (fun p => (restriction u q c b M p.val k n).comp (LinearMap.proj p))

omit [LocallyCompactSpace X] [SecondCountableTopology X]
    [LocallyCompactSpace Y] [SecondCountableTopology Y] in
theorem transition_stages (k n : ℕ) (v : (under M).H q) :
    transition u q c b M E k n (stages u q c a b M E (k+n) v) = stages u q c a b M E n v := by
  funext p
  exact LocalAdic.transition_specialize u M q c p.val _ a (LocalAdic.coordinates_closed D b p.val)
    k n (sectionGerm u q c M p.val v)

include a b H hf hM i d

theorem stages_injective {n : ℕ}
    (h : ∀ p : E, Function.Injective (LocalAdic.toLevel u M q c p.val a b n)) :
    Function.Injective (stages u q c a b M E n) := by
  intro v w e
  apply (decomposition u q c a b H hf hM i d).injective
  exact funext fun p => h p (congrFun e p)

theorem stages_range (n : ℕ) (x : family u q c b M E n) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    x ∈ (stages u q c a b M E n).range ↔
      ∀ p : E, x p ∈ (LocalAdic.toLevel u M q c p.val a b n).range := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  constructor
  · rintro ⟨v,rfl⟩ p
    exact ⟨sectionGerm u q c M p.val v,rfl⟩
  · intro h
    choose w hw using h
    obtain ⟨v,rfl⟩ := (decomposition u q c a b H hf hM i d).surjective w
    exact ⟨v,funext fun p => hw p⟩

theorem stages_surjective {n : ℕ}
    (h : ∀ p : E, Function.Surjective (LocalAdic.toLevel u M q c p.val a b n)) :
    Function.Surjective (stages u q c a b M E n) :=
  fun x => (stages_range u q c a b H hf hM i d n x).mpr fun p => h p _

theorem image_equals {k n : ℕ} (h : ∀ p : E,
    (restriction u q c b M p.val k n).range = (LocalAdic.toLevel u M q c p.val a b n).range) :
    let _ := complexModule ((pull u.σ ⊤).comp c) M q
    (stages u q c a b M E n).range = (transition u q c b M E k n).range := by
  let _ := complexModule ((pull u.σ ⊤).comp c) M q
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v,rfl⟩
    exact ⟨_,transition_stages u q c a b k n v⟩
  · rintro _ ⟨w,rfl⟩
    apply (stages_range u q c a b H hf hM i d _ _).mpr
    intro p
    rw [← h p]
    exact ⟨w p,rfl⟩
end Oka.Grauert.Exceptional
