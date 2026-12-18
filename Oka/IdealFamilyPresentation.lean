module

public import Oka.IdealFamilyDescent

/-! An epimorphism with the prescribed stalk kernels realizes the quotient uniquely. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.IdealFamily
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule Stein.Thickening LocalRank _root_.Oka.Grauert.Uniformity JetInterpolation RegularSequence Parameter Adic ComplexStalk
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y} {p y : Y} {U V W : Opens Y}
variable {I J : Type}
variable {P Q : Ideals S}

variable {L : SheafOfModules.{0} S}

theorem injective_factor {v : M ⟶ N} [Epi v] {w : N ⟶ L} {t : M ⟶ L}
    (e : v ≫ w = t) (p : Y)
    (h : ∀ x, ComplexStalk.morph c p t x = 0 → ComplexStalk.morph c p v x = 0) :
    Function.Injective (ComplexStalk.morph c p w) := by
  rw [injective_iff_map_eq_zero]
  intro y hy
  obtain ⟨x,rfl⟩ := ComplexStalk.onto c p v y
  exact h x (by rw [← e,ComplexStalk.comp]; exact hy)

include D in
theorem Local.presents_iff (h : Local P) (hM : M.IsFiniteType) {v : M ⟶ N}
    {w : quotient c P M ⟶ N} (e : proj c P M ≫ w = v) :
    Presents c P v ↔ IsIso w := by
  constructor
  · intro t
    have := t.1
    have := epi_of_epi_fac e
    exact (ClosedChange.iso_iff c w).mpr fun p =>
      ⟨injective_factor c e p (fun x hx => (h.kernel D c hM x).mpr ((t.2 p x).mp hx)),
        ComplexStalk.onto c p w⟩
  · intro i
    subst v
    refine ⟨inferInstance,fun p x => ?_⟩
    rw [ComplexStalk.comp,← h.kernel D c hM x]
    exact ⟨fun k => ComplexStalk.injective c w p (k.trans (map_zero _).symm),
      fun k => by rw [k,map_zero]⟩

def Presents.iso {B : Functions Y} (D : Thickening S B) {v : M ⟶ N} (h : Presents c P v) (k : Local P) (hM : M.IsFiniteType) :
    quotient c P M ≅ N := by
  have := (k.presents_iff D c hM (commutes c v (h.kills c))).mp h
  exact asIso (desc c v (h.kills c))
end Oka.Grauert.IdealFamily
