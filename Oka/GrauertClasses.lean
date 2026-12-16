module

public import Oka.GrauertWindow
public import Oka.LocalImage

/-! Sections representing classes in the actual homology object of a short complex. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open AnalyticSheaf Transfer
variable {Y : Type} [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W T : Opens Y} {p : Y} {I J L K : Type}
variable {M N : SheafOfModules.{0} R}
variable {A B D : SheafOfModules.{0} R}
variable {b : A ⟶ B} {d : B ⟶ D}



def lin [Fintype I] (g : I → Sec M U) (i : V ≤ U) (a : Row R I V) : Sec M V :=
  ∑ l, a l • rst M i (g l)

theorem lin_cut [Fintype I] (g : I → Sec M U) (i : V ≤ U) (a : Row R I V) (j : W ≤ V) :
    rst M j (lin g i a) = lin g (j.trans i) (cut j a) := by
  simp only [lin,cut,rst_sum,rst_smul,rst_rst]

theorem lin_act [Fintype I] (f : M ⟶ N) (g : I → Sec M U) (i : V ≤ U) (a : Row R I V) :
    action f V (lin g i a) = lin (fun l => action f U (g l)) i a := by
  simp only [lin,map_sum,map_smul]
  apply Finset.sum_congr rfl
  intro l _
  rw [action_res]

theorem lin_mix [Fintype I] [Fintype J] (g : I → Row R J U) (h : J → Sec M W)
    (i : U ≤ W) (k : V ≤ U) (a : Row R I V) :
    lin h (k.trans i) (mix g k a) = lin (fun l => lin h i (g l)) k a := by
  simp only [lin,mix,rst_sum,rst_smul,rst_rst,Finset.sum_smul,Finset.smul_sum,mul_smul]
  rw [Finset.sum_comm]

/-- A local computation of a homology sheaf. Surjectivity and boundaries
are sheaf conditions, without imposing exactness of global sections. -/
structure Model (b : A ⟶ B) (d : B ⟶ D) (M : SheafOfModules.{0} R) (U : Opens Y) where
  cl : ∀ {V : Opens Y}, V ≤ U → (s : Sec B V) → action d V s = 0 → Sec M V
  onto : ∀ {V : Opens Y} (i : V ≤ U) (s : Sec M V) (p : Y), p ∈ V →
    ∃ (W : Opens Y) (j : W ≤ V), p ∈ W ∧ ∃ x h, cl (j.trans i) x h = rst M j s
  res : ∀ {V W : Opens Y} (i : V ≤ U) (j : W ≤ V) x h h',
    cl (j.trans i) (rst B j x) h' = rst M j (cl i x h)
  sum : ∀ {V W : Opens Y} {I : Type} [Fintype I] (i : V ≤ U)
      (g : I → Sec B V) (hg : ∀ l, action d V (g l) = 0) (j : W ≤ V) (a : Row R I W) h,
    cl (j.trans i) (lin g j a) h = lin (fun l => cl i (g l) (hg l)) j a
  boundary : ∀ {V : Opens Y} (i : V ≤ U) x y h h',
    x - y ∈ Set.range (action b V) → cl i x h = cl i y h'
  exact : ∀ {V : Opens Y} (i : V ≤ U) x h, cl i x h = 0 ↔ lifts b x

theorem action_comp (b : A ⟶ B) (d : B ⟶ D) (s : Sec A U) :
    action d U (action b U s) = action (b ≫ d) U s := rfl

theorem action_null (e : b ≫ d = 0) (s : Sec A U) :
    action d U (action b U s) = 0 := by
  rw [action_comp,e]
  rfl

namespace Homology
open SiteSections
variable (C : ShortComplex (SheafOfModules.{0} R))

theorem inc_inj (V : Opens Y) : Function.Injective (action C.iCycles V) := by
  intro s t h
  have e : C.cyclesIsoKernel.hom ≫ kernel.ι C.g = C.iCycles := by simp
  have eq : action C.cyclesIsoKernel.hom V s = action C.cyclesIsoKernel.hom V t := by
    apply kernelInclusion_injective C.g V
    change action (C.cyclesIsoKernel.hom ≫ kernel.ι C.g) V s =
        action (C.cyclesIsoKernel.hom ≫ kernel.ι C.g) V t
    rw [e,h]
  have f (x : Sec C.cycles V) :
      action C.cyclesIsoKernel.inv V (action C.cyclesIsoKernel.hom V x) = x := by
    rw [action_comp,Iso.hom_inv_id]
    rfl
  exact (f s).symm.trans ((congrArg _ eq).trans (f t))

theorem inc_lift (s : Sec C.X₂ U) (h : action C.g U s = 0) :
    ∃ t : Sec C.cycles U, action C.iCycles U t = s := by
  obtain ⟨t,ht⟩ := exists_kernelSection C.g U s h
  refine ⟨action C.cyclesIsoKernel.inv U t,?_⟩
  rw [action_comp,show C.cyclesIsoKernel.inv ≫ C.iCycles = kernel.ι C.g by simp]
  exact ht

def pick (s : Sec C.X₂ U) (h : action C.g U s = 0) : Sec C.cycles U :=
  (inc_lift C s h).choose

@[simp] theorem inc_pick (s : Sec C.X₂ U) (h : action C.g U s = 0) :
    action C.iCycles U (pick C s h) = s := (inc_lift C s h).choose_spec

theorem bound (s : Sec C.X₁ U) :
    action C.iCycles U (action C.toCycles U s) = action C.f U s := by
  rw [action_comp,C.toCycles_i]

def model (U : Opens Y) : Model C.f C.g C.homology U where
  cl _ s h := action C.homologyπ _ (pick C s h)
  onto := by
    intro V i s p hp
    obtain ⟨W,j,hw,t,ht⟩ := epi_lifts C.homologyπ inferInstance V s p hp
    refine ⟨W,j,hw,action C.iCycles _ t,action_null C.iCycles_g t,?_⟩
    rw [← ht]
    apply congrArg
    apply inc_inj C
    rw [inc_pick]
  res := by
    intro V W i j x h h'
    rw [← action_res]
    apply congrArg
    apply inc_inj C
    rw [inc_pick,action_res,inc_pick]
  sum := by
    intro V W I fI i g hg j a h
    rw [← lin_act C.homologyπ (fun l => pick C (g l) (hg l))]
    apply congrArg
    apply inc_inj C
    rw [inc_pick,lin_act]
    exact congrArg (fun t => lin t j a) (funext fun l => (inc_pick C (g l) (hg l)).symm)
  boundary := by
    rintro V i x y h h' ⟨t,ht⟩
    have e : pick C x h - pick C y h' = action C.toCycles V t := by
      apply inc_inj C
      rw [map_sub,inc_pick,inc_pick,bound,ht]
    rw [← sub_eq_zero,← map_sub,e]
    exact action_null C.toCycles_comp_homologyπ _
  exact := by
    intro V i x h
    let D := ShortComplex.mk C.toCycles C.homologyπ C.toCycles_comp_homologyπ
    have he : D.Exact := ShortComplex.exact_of_g_is_cokernel _ C.homologyIsCokernel
    constructor
    · intro hx p hp
      obtain ⟨W,j,hw,t,ht⟩ := (Transfer.exact_iff D).mp he V (pick C x h) hx p hp
      refine ⟨W,j,hw,t,?_⟩
      change action C.toCycles _ t = rst C.cycles j (pick C x h) at ht
      rw [← bound,ht,action_res,inc_pick]
    · intro hx
      choose W j hw t ht using fun p : V => hx p p.property
      apply local_eq _ j (fun p hp => ⟨⟨p,hp⟩,hw ⟨p,hp⟩⟩)
      intro p
      have e : rst C.cycles (j p) (pick C x h) = action C.toCycles _ (t p) := by
        apply inc_inj C
        rw [action_res,inc_pick,bound,ht]
      rw [rst_zero,← action_res,e]
      exact action_null C.toCycles_comp_homologyπ _

end Homology

end Oka.Grauert
