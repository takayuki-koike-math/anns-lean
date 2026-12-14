module

public import ANNS.ChapterI.TorusInvariantDerivative

/-! # Actual smooth periodic functions and their descended directional derivatives

Smoothness is on the Euclidean covering space. The actual Frechet derivative
is constant on quotient fibers, so it descends to a smooth periodic function.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Filter MeasureTheory Topology
open scoped ContDiff

namespace ANNS.TorusSmooth
open TorusL2

def space (n : ℕ) : Submodule ℂ C(Torus n,ℂ) where
  carrier := {f | ContDiff ℝ ∞ (TorusL2.lift f)}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun _ : Fin n → ℝ ↦ (0 : ℂ))
    exact contDiff_const
  add_mem' := by
    intro f g hf hg
    change ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ f (quotientMap n x)+g (quotientMap n x))
    exact hf.add hg
  smul_mem' c f hf := by
    change ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ c • f (quotientMap n x))
    exact ContDiff.const_smul c hf

def cover {n : ℕ} (f : space n) : (Fin n → ℝ) → ℂ := TorusL2.lift f.val

theorem cover_smooth {n : ℕ} (f : space n) : ContDiff ℝ ∞ (cover f) := f.property

theorem cover_injective (n : ℕ) : Injective (cover (n := n)) := by
  intro f g h
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  obtain ⟨x,rfl⟩ := quotient_surjective n t
  exact congrFun h x

def sectionMap (n : ℕ) (t : Torus n) : Fin n → ℝ := (quotient_surjective n t).choose

theorem sectionMap_spec (n : ℕ) (t : Torus n) : quotientMap n (sectionMap n t)=t :=
  (quotient_surjective n t).choose_spec

theorem cover_translate {n : ℕ} (f : space n) (a : Fin n → ℝ) (ha : quotientMap n a=0) :
    (fun x ↦ cover f (x+a))=cover f := by
  funext x
  change f.val (quotientHom n (x+a))=f.val (quotientMap n x)
  rw [map_add]
  change f.val (quotientMap n x+quotientMap n a)=_
  rw [ha,add_zero]

theorem fderiv_fiber {n : ℕ} (f : space n) (x y : Fin n → ℝ)
    (h : quotientMap n x=quotientMap n y) : fderiv ℝ (cover f) x=fderiv ℝ (cover f) y := by
  have ha : quotientMap n (y-x)=0 := by
    change quotientHom n (y-x)=0
    rw [map_sub]
    change quotientMap n y-quotientMap n x=0
    rw [h,sub_self]
  have he := congrArg (fun u ↦ fderiv ℝ u x) (cover_translate f (y-x) ha)
  rw [fderiv_comp_add_right] at he
  have hx : x+(y-x)=y := by abel
  rw [hx] at he
  exact he.symm

def derivativeValue {n : ℕ} (v : Fin n → ℝ) (f : space n) (t : Torus n) : ℂ :=
  fderiv ℝ (cover f) (sectionMap n t) v

theorem derivativeValue_lift {n : ℕ} (v : Fin n → ℝ) (f : space n) :
    TorusL2.lift (derivativeValue v f)=fun x ↦ fderiv ℝ (cover f) x v := by
  funext x
  change fderiv ℝ (cover f) (sectionMap n (quotientMap n x)) v=_
  rw [fderiv_fiber f _ x (sectionMap_spec n _)]

theorem derivativeValue_smooth {n : ℕ} (v : Fin n → ℝ) (f : space n) :
    ContDiff ℝ ∞ (TorusL2.lift (derivativeValue v f)) := by
  rw [derivativeValue_lift]
  exact (cover_smooth f).fderiv_right (by simp) |>.clm_apply contDiff_const

def derivative {n : ℕ} (v : Fin n → ℝ) (f : space n) : space n :=
  ⟨⟨derivativeValue v f,(quotient_isQuotientMap n).continuous_iff.mpr
    (derivativeValue_smooth v f).continuous⟩,derivativeValue_smooth v f⟩

theorem cover_derivative {n : ℕ} (v : Fin n → ℝ) (f : space n) :
    cover (derivative v f)=fun x ↦ fderiv ℝ (cover f) x v := derivativeValue_lift v f

theorem derivative_flow {n : ℕ} (v : Fin n → ℝ) (f : space n) (x : Torus n) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f.val (x+quotientMap n (s • v)))
      ((derivative v f).val (x+quotientMap n (t • v))) t := by
  obtain ⟨y,rfl⟩ := quotient_surjective n x
  have he (s : ℝ) : f.val (quotientMap n y+quotientMap n (s • v))=cover f (y+s • v) := rfl
  simp_rw [he]
  have h := ((cover_smooth f).differentiable (by simp)).differentiableAt.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).smul_const v |>.const_add y)
  change HasDerivAt (fun s : ℝ ↦ cover f (y+s • v))
    (derivativeValue v f (quotientMap n (y+t • v))) t
  rw [show derivativeValue v f (quotientMap n (y+t • v))=
    fderiv ℝ (cover f) (y+t • v) v from congrFun (derivativeValue_lift v f) (y+t • v)]
  simpa only [Function.comp_def,id_eq,one_smul] using h

theorem integral_derivative {n : ℕ} (v : Fin n → ℝ) (f : space n) :
    (∫ x,(derivative v f).val x ∂haar n)=0 :=
  integral_flow_derivative_zero f.val (derivative v f).val v (derivative_flow v f)

end ANNS.TorusSmooth
