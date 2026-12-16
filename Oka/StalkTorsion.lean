module

public import Oka.ProperReduction

/-! Kernel of the action of a parameter after taking the higher direct image. Boundaries of degree zero are treated separately. -/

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
variable (b : Atlas B) (h : Coherent A.R M) (a : M ⟶ M)
variable {P Q T : SheafOfModules.{0} B.R}



section
omit [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X] [T2Space Y]

theorem morph_mono {F : SheafOfModules.{0} B.R} {L : SheafOfModules.{0} B.R}
    (e : F ⟶ L) [Mono e] (p : Y) : Function.Injective (morph p e) := by
  intro x y eq
  obtain ⟨U,_,hu,s,rfl⟩ := repr x (show p ∈ (⊤ : Opens Y) from trivial)
  obtain ⟨V,i,hv,t,rfl⟩ := repr y hu
  rw [morph_germ,morph_germ] at eq
  obtain ⟨W,hw,j,k,he⟩ := common eq
  rw [← action_res,← action_res] at he
  rw [← at_res j hw,← at_res k hw t,Cech.inj (inferInstanceAs (Mono e)) _ he]

def fromKernel (E : Calc g C M q P) : Cy g C (kernel a) (q+1) →ₗ[K B] G P p :=
  (classes E C.mem).comp (cycleMap g C (kernel.ι a) _)

theorem fromKernel_fg [IsNoetherianRing (K B)] (E : Calc g C M q P)
    (D : Calc g C (kernel a) q T) (ht : Small T p) :
    (fromKernel g C a E).range.FG := by
  apply fg_range _ (classes D C.mem) ht (Z := ⊥) Submodule.fg_bot
  intro x hx
  obtain ⟨s,hs⟩ := (classes_zero D C.mem _).mp hx
  apply (classes_zero E C.mem _).mpr
  exact ⟨send g C (kernel.ι a) q s,(commute g C _ s).trans
    (congrArg (send g C (kernel.ι a) (q+1)) hs)⟩

theorem kernel_range (E : Calc g C M q P) (x : Cy g C M (q+1))
    (e : send g C a _ x.val = 0) : classes E C.mem x ∈ (fromKernel g C a E).range := by
  obtain ⟨t,ht⟩ := send_kernel g C _ x.val e
  have hd : diff g C (kernel a) (q+1) t = 0 := by
    apply send_mono g C (kernel.ι a) _
    rw [map_zero,← commute,ht]
    exact x.property
  exact ⟨⟨t,hd⟩,congrArg (classes E C.mem) (Subtype.ext ht)⟩

def Pairs (q : ℕ) : Submodule (K B) (Cy g C M (q+1) × Tm g C M q) where
  carrier := {x | send g C a _ x.1.val = diff g C M _ x.2}
  zero_mem' := by simp
  add_mem' := by
    rintro ⟨x,w⟩ ⟨y,v⟩ hx hy
    change send g C a _ (x.val + y.val) = diff g C M _ (w + v)
    rw [map_add,map_add,show send g C a _ x.val = _ from hx,show send g C a _ y.val = _ from hy]
  smul_mem' := by
    rintro r ⟨x,w⟩ hx
    change send g C a _ (r • x.val) = diff g C M _ (r • w)
    rw [map_smul,map_smul,show send g C a _ x.val = _ from hx]

def record (E : Calc g C M q P) : Pairs g C a q →ₗ[K B] G P p :=
  (classes E C.mem).comp ((LinearMap.fst _ _ _).comp (Pairs g C a q).subtype)

def defect (n : ℕ) : Pairs g C a (n+1) →ₗ[K B] Cy g C (cokernel a) (n+1) :=
  ((send g C (cokernel.π a) (n+1)).comp
    ((LinearMap.snd _ _ _).comp (Pairs g C a (n+1)).subtype)).codRestrict _ (by
    intro t
    have e : send g C a _ t.val.1.val = diff g C M _ t.val.2 := t.property
    change diff g C (cokernel a) (n+1) (send g C (cokernel.π a) _ t.val.2) = 0
    rw [commute,← e,send_zero g C (cokernel.condition a)])

end


include b h in
theorem record_fg [IsNoetherianRing (K B)] (E : Calc g C M q P)
    (D : Calc g C (kernel a) q T) (ht : Small T p)
    (F : Calc g C (cokernel a) (q-1) Q) (hq : Small Q p) :
    (record g C a E).range.FG := by
  have hf := fromKernel_fg g C a E D ht
  cases q with
  | zero =>
    apply hf.of_le
    rintro _ ⟨t,rfl⟩
    exact kernel_range g C a E t.val.1
      ((show send g C a _ t.val.1.val = diff g C M 0 t.val.2 from t.property).trans
        (diff_zero _ _ _))
  | succ n =>
    change Calc g C (cokernel a) n Q at F
    apply fg_range _ ((classes F C.mem).comp (defect g C a n)) hq hf
    intro t hx
    have e : send g C a _ t.val.1.val = diff g C M _ t.val.2 := t.property
    obtain ⟨s,hs⟩ := (classes_zero F C.mem _).mp hx
    obtain ⟨r,hr⟩ := remove_boundary g C b h a s
    have he : send g C (cokernel.π a) (n+1) (t.val.2 - diff g C M _ r) = 0 := by
      rw [map_sub,hr]
      exact sub_eq_zero.mpr hs.symm
    obtain ⟨w,hw⟩ := send_exact g C b a h h _ he
    let v : Cy g C M (n+2) := ⟨diff g C M _ w,square g C _⟩
    have hv : classes E C.mem v = 0 := (classes_zero E C.mem _).mpr ⟨w,rfl⟩
    have hy : send g C a _ (t.val.1 - v).val = 0 := by
      change send g C a _ (t.val.1.val - diff g C M _ w) = 0
      rw [map_sub,← commute,e,hw,map_sub,square,sub_zero,sub_self]
    have hy' := kernel_range g C a E (t.val.1 - v) hy
    rw [map_sub,hv,sub_zero] at hy'
    exact hy'

include b h in
theorem torsion_finite [IsNoetherianRing (K B)] {L : SheafOfModules.{0} B.R}
    (z : B.Global) (E : Calc g C M q P)
    (F : Calc g C (cokernel (Cuts.multiply M (scalar g z))) (q-1) Q)
    (D : Calc g C (kernel (Cuts.multiply M (scalar g z))) q T)
    (hq : Small Q p) (ht : Small T p)
    (e : L ⟶ P) [Mono e] (he : e ≫ Cuts.multiply P z = 0) : Small L p := by
  let u := Cuts.multiply M (scalar g z)
  have h' := record_fg g C b h u E D ht F hq
  apply (Submodule.fg_map_iff (morph p e) (morph_mono e p)).mp
  apply h'.of_le
  rintro _ ⟨x,_,rfl⟩
  obtain ⟨y,hy⟩ := classes_onto E C.mem (morph p e x)
  let v := cycleMap g C u (q+1) y
  have hv : classes E C.mem v = 0 := by
    have e' : morph p (Cuts.multiply (Term g C M (q+1)) z) y.val = v.val := by
      rw [← scalar_send]
      rfl
    rw [← classes_scalar E C.mem z y v e',hy]
    exact zero_morph he _
  obtain ⟨w,hw⟩ := (classes_zero E C.mem v).mp hv
  exact ⟨⟨(y,w),hw.symm⟩,hy⟩

end Oka.Grauert.AtPoint
