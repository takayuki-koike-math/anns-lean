module

public import Oka.TraceBaseSquare

/-! Injectivity and surjectivity can be checked after passage to a commutative square with vertical isomorphisms. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.TraceBase
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Parameter Stein.Open ComplexStalk StalkRing StalkModule Adic Locality LocalAdic Serre Saturation RegularSequence SiteSections Stein.Thickening LocalBase IdealFamily ProperBase
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g) {M N : SheafOfModules.{0} R}
variable {V W' : Opens Y} {E : Set Y}
variable {L N' : SheafOfModules.{0} S}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)
variable [T2Space X]
variable [T2Space Y]
variable (d : ℂ →+* Coeff R ⊤) (a : Atlas A) (b : Atlas B)
variable (hf : ProperSupport f M) (hM : Coherent R M)
variable {P Q : Ideals S} (l : Local P)
variable {J : Ideal (stalk S p)} (e : P p = J) (W : Equations S p J)
variable (hw : W.closedAt D) (k : zeros P ⊆ {p})

theorem compare_square {E F G H : Type} {r : E → F} {s : G → H} {i : E → G} {j : F → H}
    (hi : Function.Bijective i) (hj : Function.Bijective j) (t : ∀ x, j (r x) = s (i x)) :
    (Function.Injective r ↔ Function.Injective s) ∧
    (Function.Surjective r ↔ Function.Surjective s) := by
  constructor
  · constructor
    · intro h x y e
      obtain ⟨x,rfl⟩ := hi.2 x
      obtain ⟨y,rfl⟩ := hi.2 y
      exact congrArg i (h (hj.1 ((t x).trans (e.trans (t y).symm))))
    · intro h x y e
      exact hi.1 (h ((t x).symm.trans ((congrArg j e).trans (t y))))
  · constructor
    · intro h z
      obtain ⟨y,rfl⟩ := hj.2 z
      obtain ⟨x,rfl⟩ := h y
      exact ⟨i x,(t x).symm⟩
    · intro h z
      obtain ⟨w,hw⟩ := h (j z)
      obtain ⟨x,rfl⟩ := hi.2 w
      exact ⟨x,hj.1 ((t x).trans hw)⟩

include b hf e k in
theorem compare (n : ℕ) :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p (TraceTower.piece u d P M n) q
    let r := LocalAdic.change u M q c p W a hw n
    let s := TraceIdeal.reduce u q p d M (l.pow D n)
    (Function.Injective r ↔ Function.Injective s) ∧
      (Function.Surjective r ↔ Function.Surjective s) := by
  intro _ _ r s
  exact compare_square (r := r) (s := s)
    (sourceEquiv u q c p hf e n rfl).bijective
    (identify u q c p d a b hf l e W hw k n).bijective
    (square u q c p d a b hf l e W hw k n)

include b hf e k in
theorem compare_first :
    let _ := TraceGerm.moduleAt u.σ p M q
    let _ := TraceGerm.moduleAt u.σ p (TraceIdeal.cut u d P M) q
    let r := LocalAdic.change u M q c p W a hw 1
    let s := TraceIdeal.reduce u q p d M l
    (Function.Injective r ↔ Function.Injective s) ∧
      (Function.Surjective r ↔ Function.Surjective s) := by
  intro _ _ r s
  exact compare_square (r := r) (s := s)
    (sourceEquiv u q c p hf e 1 (congrFun (TraceStability.power_one P D).symm p)).bijective
    (first u q c p d a b hf l e W hw k).bijective
    (first_square u q c p d a b hf l e W hw k)
end Oka.Grauert.TraceBase
