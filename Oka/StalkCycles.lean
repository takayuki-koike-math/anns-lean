module

public import Oka.ModuleStalk

/-! Cohomology classes at a stalk from a local calculation on neighbourhoods. The resulting map respects multiplication by base functions. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AtPoint
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf SiteSections
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W T : Opens Y} {p : Y} {I J L : Type}
variable {M N F : SheafOfModules.{0} B.R}
variable {A D : SheafOfModules.{0} B.R} {a : A ⟶ M} {d : M ⟶ D}
variable (E : Model a d N U) (hp : p ∈ U)


theorem rep_ker (d : M ⟶ D) (x : LinearMap.ker (morph p d)) (hp : p ∈ U) :
    ∃ (V : Opens Y) (_ : V ≤ U) (hv : p ∈ V) (s : Sec M V),
      action d V s = 0 ∧ germ M hv s = x.val := by
  obtain ⟨V,i,hv,s,e⟩ := repr x.val hp
  have h : morph p d x.val = 0 := x.property
  rw [← e,morph_germ] at h
  obtain ⟨W,hw,j,hj⟩ := vanishes h
  exact ⟨W,j.trans i,hw,rst M j s,by rw [action_res,hj],by rw [at_res,e]⟩

abbrev CZ (d : M ⟶ D) (p : Y) := ↥(LinearMap.ker (morph p d))

include hp in
theorem class_exists (E : Model a d N U) (x : CZ d p) :
    ∃ z : G N p, ∀ {V : Opens Y} (i : V ≤ U) (hv : p ∈ V)
      (s : Sec M V) (hs : action d V s = 0), germ M hv s = x.val →
        z = germ N hv (E.cl i s hs) := by
  obtain ⟨V,i,hv,t,ht,et⟩ := rep_ker d x hp
  refine ⟨germ N hv (E.cl i t ht),?_⟩
  intro W j hw s hs es
  obtain ⟨T,hT,k,l,e⟩ := common (et.trans es.symm)
  have h₁ : action d T (rst M k t) = 0 := by rw [action_res,ht,rst_zero]
  have h₂ : action d T (rst M l s) = 0 := by rw [action_res,hs,rst_zero]
  have eq : E.cl (k.trans i) (rst M k t) h₁ = E.cl (l.trans j) (rst M l s) h₂ :=
    E.boundary _ _ _ _ _ ⟨0,by rw [map_zero,e,sub_self]⟩
  rw [E.res i k t ht h₁,E.res j l s hs h₂] at eq
  exact (at_res k hT _).symm.trans ((congrArg (germ N hT) eq).trans (at_res l hT _))

def assign (E : Model a d N U) (hp : p ∈ U) (x : CZ d p) := (class_exists hp E x).choose

theorem assign_eq (E : Model a d N U) (hp : p ∈ U) {x : CZ d p} (i : V ≤ U)
    (hv : p ∈ V) (s : Sec M V) (hs : action d V s = 0) (e : germ M hv s = x.val) :
    assign E hp x = germ N hv (E.cl i s hs) :=
  (class_exists hp E x).choose_spec i hv s hs e

theorem cl_add (E : Model a d N U) (i : V ≤ U) (x y : Sec M V)
    (hx : action d V x = 0) (hy : action d V y = 0) (h : action d V (x+y) = 0) :
    E.cl i (x+y) h = E.cl i x hx + E.cl i y hy := by
  let g (j : Bool) := if j then y else x
  have hg (j) : action d V (g j) = 0 := by cases j; exact hx; exact hy
  have he : lin g le_rfl 1 = x+y := by simp [lin,g,add_comm]
  have hs : action d V (lin g le_rfl 1) = 0 := by rw [he,h]
  have e := E.sum i g hg le_rfl 1 hs
  have eq : E.cl i (x+y) h = E.cl i (lin g le_rfl 1) hs :=
    E.boundary _ _ _ _ _ ⟨0,by rw [map_zero,he,sub_self]⟩
  rw [eq,e]
  simp [lin,g,add_comm]

theorem cl_mul (E : Model a d N U) (i : V ≤ U) (x : Sec M V) (z : Coeff B.R V)
    (hx : action d V x = 0) (h : action d V (z • x) = 0) :
    E.cl i (z • x) h = z • E.cl i x hx := by
  let g (_ : Unit) := x
  let w (_ : Unit) := z
  have he : lin g le_rfl w = z • x := by simp [lin,g,w]
  have hs : action d V (lin g le_rfl w) = 0 := by rw [he,h]
  have e := E.sum i g (fun _ => hx) le_rfl w hs
  have eq : E.cl i (z • x) h = E.cl i (lin g le_rfl w) hs :=
    E.boundary _ _ _ _ _ ⟨0,by rw [map_zero,he,sub_self]⟩
  rw [eq,e]
  simp [lin,g,w]


def classes (E : Model a d N U) (hp : p ∈ U) : CZ d p →ₗ[K B] G N p where
  toFun := assign E hp
  map_add' x y := by
    obtain ⟨V,i,hv,s,hs,es⟩ := rep_ker d x hp
    obtain ⟨W,j,hw,t,ht,et⟩ := rep_ker d y hv
    have hs' : action d W (rst M j s) = 0 := by rw [action_res,hs,rst_zero]
    have hh : action d W (rst M j s + t) = 0 := by rw [map_add,hs',ht,zero_add]
    have ex : germ M hw (rst M j s) = x.val := by rw [at_res,es]
    have e : germ M hw (rst M j s + t) = (x+y).val := by rw [at_add,ex,et]; rfl
    rw [assign_eq E hp _ hw _ hh e,assign_eq E hp (j.trans i) hw _ hs' ex,
      assign_eq E hp (j.trans i) hw _ ht et,cl_add E _ _ _ hs' ht,at_add]
  map_smul' z x := by
    obtain ⟨V,i,hv,s,hs,es⟩ := rep_ker d x hp
    let b := ρ B.R (le_top (a := V)) z.val
    have hh : action d V (b • s) = 0 := by rw [map_smul,hs,smul_zero]
    have e : germ M hv (b • s) = (z • x).val := by rw [at_scale,es]; rfl
    rw [assign_eq E hp i hv _ hh e,assign_eq E hp i hv _ hs es,cl_mul E _ _ _ hs,
      show germ N hv (b • _) = _ from at_scale hv z _]
    rfl

theorem classes_onto (E : Model a d N U) (hp : p ∈ U) : Function.Surjective (classes E hp) := by
  intro y
  obtain ⟨V,i,hv,s,rfl⟩ := repr y hp
  obtain ⟨W,j,hw,x,hx,he⟩ := E.onto i s p hv
  let t : CZ d p := ⟨germ M hw x,by rw [LinearMap.mem_ker,morph_germ,hx,at_zero]⟩
  refine ⟨t,?_⟩
  change assign E hp t = _
  rw [assign_eq E hp (j.trans i) hw x hx rfl,he,at_res]

theorem classes_zero (E : Model a d N U) (hp : p ∈ U) (x : CZ d p) :
    classes E hp x = 0 ↔ ∃ y, morph p a y = x.val := by
  obtain ⟨V,i,hv,s,hs,es⟩ := rep_ker d x hp
  change assign E hp x = 0 ↔ _
  rw [assign_eq E hp i hv s hs es]
  constructor
  · intro h
    obtain ⟨W,hw,k,hk⟩ := vanishes h
    have ht : action d W (rst M k s) = 0 := by rw [action_res,hs,rst_zero]
    rw [← E.res i k _ hs ht,E.exact] at hk
    obtain ⟨T,j,hT,t,he⟩ := hk p hw
    exact ⟨germ A hT t,by rw [morph_germ,he,at_res,at_res,es]⟩
  · rintro ⟨y,hy⟩
    obtain ⟨W,k,hw,t,rfl⟩ := repr y hv
    rw [morph_germ] at hy
    obtain ⟨T,hT,j,l,e⟩ := common (hy.trans es.symm)
    have ht : action d T (rst M l s) = 0 := by rw [action_res,hs,rst_zero]
    rw [← at_res l hT,← E.res i l _ hs ht]
    refine (congrArg (germ N hT) ((E.exact _ _ ht).mpr ?_)).trans (at_zero hT)
    intro z hz
    exact ⟨_,le_rfl,hz,rst A j t,by rw [action_res,e,rst_id]⟩

theorem classes_scalar (E : Model a d N U) (hp : p ∈ U) (z : B.Global)
    (x y : CZ d p) (e : morph p (Cuts.multiply M z) x.val = y.val) :
    morph p (Cuts.multiply N z) (classes E hp x) = classes E hp y := by
  obtain ⟨V,i,hv,s,hs,es⟩ := rep_ker d x hp
  rw [← es,morph_germ] at e
  let b := ρ B.R (le_top (a := V)) z
  have hh : action d V (b • s) = 0 := by rw [map_smul,hs,smul_zero]
  change morph _ _ (assign E hp x) = assign E hp y
  rw [assign_eq E hp i hv _ hs es,assign_eq E hp i hv _ hh e,morph_germ,cl_mul E _ _ _ hs]
  rfl

end Oka.Grauert.AtPoint
