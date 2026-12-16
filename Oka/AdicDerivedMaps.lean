module

public import Oka.AdicMaps
public import Oka.AdicMultiples

/-! The higher direct-image stalk as a linear functor on modules, and the maps to and between quotients. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Adic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein Horseshoe
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}
open Cartan Parameter ComplexStalk
variable {l m r : List (Coeff S ⊤)}
variable {z w t : Coeff S ⊤}
variable (q : ℕ) (c : ℂ →+* Coeff S ⊤) (p : Y)


abbrev E (M : SheafOfModules.{0} R) := G c (Parameter.image u M q) p

abbrev pushMap (a : M ⟶ N) : E u q c p M →ₗ[ℂ] E u q c p N :=
  morph c p (((direct u.σ).rightDerived q).map a)

theorem push_comp {P : SheafOfModules.{0} R} (a : M ⟶ N) (b : N ⟶ P) (x : E u q c p M) :
    pushMap u q c p (a ≫ b) x = pushMap u q c p b (pushMap u q c p a x) := by
  rw [pushMap,Functor.map_comp,ComplexStalk.comp]

theorem push_id (x : E u q c p M) : pushMap u q c p (𝟙 M) x = x := by
  rw [pushMap,CategoryTheory.Functor.map_id,ComplexStalk.id]

theorem push_zero {P : SheafOfModules.{0} R} {a : M ⟶ N} {b : N ⟶ P} (e : a ≫ b = 0)
    (x : E u q c p M) : pushMap u q c p b (pushMap u q c p a x) = 0 :=
  zero_morph c (by rw [← Functor.map_comp,e,Horseshoe.derived_zero]) x

abbrev toCut (M : SheafOfModules.{0} R) (l : List (Coeff S ⊤)) :=
  pushMap u q c p (out u M l)

abbrev step (M : SheafOfModules.{0} R) (h : Refines l m) :=
  pushMap u q c p (arrow u (𝟙 M) h)

theorem step_comp (h : Refines l m) (e : Refines m r) (x : E u q c p (Q u M l)) :
    step u q c p M e (step u q c p M h x) = step u q c p M (h.trans e) x := by
  unfold step
  rw [← push_comp,arrow_comp,Category.id_comp]

theorem step_id (h : Refines l l) (x : E u q c p (Q u M l)) : step u q c p M h x = x := by
  rw [step,arrow_id,push_id]

theorem step_toCut (h : Refines l m) (x : E u q c p M) :
    step u q c p M h (toCut u q c p M l x) = toCut u q c p M m x := by
  rw [step,toCut,← push_comp,out_arrow,Category.id_comp]

theorem toCut_natural (a : M ⟶ N) (h : Refines l m) (x : E u q c p M) :
    pushMap u q c p (arrow u a h) (toCut u q c p M l x) =
      toCut u q c p N m (pushMap u q c p a x) := by
  rw [toCut,toCut,← push_comp,← push_comp,out_arrow]

theorem toCut_cons (z : Coeff S ⊤) (l : List (Coeff S ⊤)) (x : E u q c p M) :
    toCut u q c p M (z::l) x =
      toCut u q c p (fibre u M z) l (pushMap u q c p (proj u M z) x) :=
  push_comp u q c p _ _ x

theorem step_cons (h : Refines l m) (e : z = t*w)
    (x : E u q c p (Q u M (z::l))) :
    step u q c p M (h.cons e) x = pushMap u q c p (arrow u (reduce T (𝟙 M)
      (pull_factor u e)) h) x := by
  rw [step,arrow_cons u (𝟙 M) h e]
  rfl

end Oka.Grauert.Adic
