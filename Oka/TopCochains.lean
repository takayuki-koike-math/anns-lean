module

public import Oka.ProperTorsion

/-! Top Čech cochains and simultaneous reduction by any finite list of functions. All scalar actions are the pullbacks of the given base functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein AnalyticSheaf Transfer
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {p : Y} {V W U : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
open Cech SiteSections
variable {M N L : SheafOfModules.{0} A.R}
variable (g : Map A B f) (C : PairCover A f p) {n q : ℕ}
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]
open Montel
variable (b : Atlas B) (hM : Coherent A.R M)
variable {P Q T : SheafOfModules.{0} B.R}


section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]

theorem at_top (e : C.s.card ≤ q+1) (x : Tm g C M (q+1)) : diff g C M (q+1) x = 0 := by
  obtain ⟨V,_,hv,t,rfl⟩ := repr x C.mem
  rw [diff,morph_germ]
  apply Eq.trans _ (at_zero hv)
  apply congrArg
  funext w
  have : q+2 ≤ C.s.card := by simpa using (Pick.bound (l := C.s.toList) (n := q+2) w)
  omega

def allCycles (e : C.s.card ≤ q+1) (M : SheafOfModules.{0} A.R) :
    Tm g C M (q+1) →ₗ[K B] Cy g C M (q+1) :=
  LinearMap.id.codRestrict _ (fun x => at_top g C e x)

def topMap (e : C.s.card ≤ q+1) (E : Calc g C M q P) :
    Tm g C M (q+1) →ₗ[K B] G P p :=
  (classes E C.mem).comp (allCycles g C e M)

theorem topMap_onto (e : C.s.card ≤ q+1) (E : Calc g C M q P) :
    Function.Surjective (topMap g C e E) :=
  (classes_onto E C.mem).comp (fun x => ⟨x.val,rfl⟩)

theorem topMap_zero (e : C.s.card ≤ q+1) (E : Calc g C M q P) (x : Tm g C M (q+1)) :
    topMap g C e E x = 0 ↔ ∃ y, diff g C M q y = x :=
  classes_zero E C.mem _

theorem topMap_mul (e : C.s.card ≤ q+1) (E : Calc g C M q P)
    (z : B.Global) (x : Tm g C M (q+1)) :
    topMap g C e E (send g C (Cuts.multiply M (scalar g z)) _ x) =
      morph p (Cuts.multiply P z) (topMap g C e E x) := by
  rw [scalar_send]
  exact (classes_scalar E C.mem z _ _ rfl).symm

end

abbrev upstairs (l : List B.Global) (M : SheafOfModules.{0} A.R) :=
  Cuts.modList M (l.map (scalar g))

abbrev reduce (l : List B.Global) (M : SheafOfModules.{0} A.R) :=
  Cuts.toMod M (l.map (scalar g))

include b hM in
theorem reduce_zero (e : C.s.card ≤ q+1) (E : Calc g C M q P)
    (l : List B.Global) (u : P ⟶ T) (hu : ∀ z ∈ l, Cuts.multiply P z ≫ u = 0)
    (x : Tm g C M (q+1)) (hx : send g C (reduce g l M) _ x = 0) :
    morph p u (topMap g C e E x) = 0 := by
  induction l generalizing x with
  | nil =>
    have h : x = 0 := by
      obtain ⟨V,_,hv,t,rfl⟩ := repr x C.mem
      rw [send,morph_germ] at hx
      exact hx
    rw [h,map_zero,map_zero]
  | cons z l ih =>
    let D := upstairs g l M
    let a := Cuts.multiply D (scalar g z)
    have hd : Coherent A.R D := Cuts.coherent hM _
    have he : send g C (cokernel.π a) _ (send g C (reduce g l M) _ x) = 0 := by
      rw [send_comp]
      exact hx
    obtain ⟨y,hy⟩ := send_exact g C b a hd hd _ he
    obtain ⟨w,rfl⟩ := send_onto g C b (reduce g l M) hM hd q y
    have hs : send g C (reduce g l M) _
        (x - send g C (Cuts.multiply M (scalar g z)) _ w) = 0 := by
      rw [map_sub,send_comp,Cuts.natural,← send_comp]
      exact sub_eq_zero.mpr hy.symm
    have ht := ih (fun s h => hu s (List.mem_cons_of_mem z h)) _ hs
    rw [map_sub,topMap_mul,map_sub,zero_morph (hu z List.mem_cons_self),sub_zero] at ht
    exact ht

end Oka.Grauert.AtPoint
