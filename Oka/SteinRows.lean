module

public import Oka.CompactCover

/-! Finite free rows in the sheaf category, and coherence of relations on a
finite family of sections of an arbitrary coherent module. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Presentation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf SiteSections Stein
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I J : Type} {U V W : Opens X} {A : Functions X}


section
variable (R I)

def tpre (I : Type) : PresheafOfModules R.obj := {
    obj := fun V => ModuleCat.of (Coeff R V.unop) (Row R I V.unop)
    map := fun {U V} i => ModuleCat.ofHom (X := ModuleCat.of (Coeff R U.unop) (Row R I U.unop))
      (Y := (ModuleCat.restrictScalars (R.obj.map i).hom).obj (ModuleCat.of (Coeff R V.unop) (Row R I V.unop)))
      { toFun := cut (R := R) (I := I) i.unop.le
        map_add' := fun _ _ => funext fun _ => map_add _ _ _
        map_smul' := fun _ _ => funext fun _ => map_mul _ _ _ }
    map_id := by intro U; ext x; exact cut_id x
    map_comp := by intro U V W i j; ext x; exact (cut_cut j.unop.le i.unop.le (show Row R I _ from x)).symm }
def tuples (I : Type) : SheafOfModules.{0} R where
  val := tpre R I
  isSheaf := by
    apply (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing _).mpr
    intro J V s h
    change ∀ i j, cut (R := R) (I := I) (inf_le_left (b := V j)) (s i) = cut (R := R) (I := I) inf_le_right (s j) at h
    change ∃! x : Row R I (iSup V), ∀ i, cut (le_iSup V i) x = s i
    have e (u : I) (i j : J) : ρ R (inf_le_left (b := V j)) (s i u) =
        ρ R inf_le_right (s j u) := congrFun (h i j) u
    have ex (u : I) := R.existsUnique_gluing' V (iSup V) (fun i => homOfLE (le_iSup V i))
      le_rfl (fun i => s i u) (e u)
    choose x hx using fun u => (ex u).exists
    exact ⟨x,fun i => funext fun u => hx u i,fun y hy => funext fun u =>
      (ex u).unique (fun i => congrFun (hy i) u) (hx u)⟩
end

variable [Fintype I]

def project (s : I → Sec M ⊤) : tuples R I ⟶ M where
  val := {
    app := fun U => ModuleCat.ofHom (X := ModuleCat.of (Coeff R U.unop) (Row R I U.unop))
      (Y := Sec M U.unop)
      { toFun := lin s (le_top (a := U.unop))
        map_add' := lin_add s _
        map_smul' := fun a x => lin_smul s _ x a }
    naturality := by
      intro U V i
      ext x
      exact (lin_cut s le_top x i.unop.le).symm }

theorem tuples_coherent (h : Coherent R (SheafOfModules.unit R)) : Coherent R (tuples R I) := by
  constructor
  · apply Thickening.finite_of
    intro p
    let e (j : I) : Sec (tuples R I) ⊤ := Pi.single (M := fun _ : I => Coeff R ⊤) j (1 : Coeff R ⊤)
    refine ⟨⊤,trivial,I,inferInstance,e,?_⟩
    intro W i t x hx
    refine ⟨W,le_rfl,hx,(Submodule.mem_span_range_iff_exists_fun _).mpr
      ⟨(show Row R I W from t),?_⟩⟩
    rw [rst_id]
    change (∑ j, t j • cut i (Pi.single (M := fun _ : I => Coeff R ⊤) j (1 : Coeff R ⊤))) = (show Row R I W from t)
    funext u
    rw [Finset.sum_apply,Finset.sum_eq_single u]
    · simp [cut]
    · intro j _ hj
      simp [cut,Pi.single_eq_of_ne (Ne.symm hj)]
    · simp
  · intro U n φ
    apply kernel_of_solved
    intro p hp
    let s : Fin n → Row R I U := cols _ _ φ
    have eq {W : Opens X} (i : W ≤ U) (a : Row R (Fin n) W) :
        Equation (tuples R I) (cols _ _ φ) i a ↔ mix s i a = 0 := by
      change (∑ j, a j • cut i (s j)) = 0 ↔ _
      rw [funext_iff]
      simp only [Finset.sum_apply,Pi.smul_apply,cut,smul_eq_mul,Pi.zero_apply]
      exact funext_iff.symm
    obtain ⟨V,i,hv,L,fl,G,hG,gen⟩ := syzygies h s hp
    exact ⟨V,i,hv,L,fl,G,fun j => (eq _ _).mpr (hG j),
      fun W k a ha => gen W k a ((eq _ _).mp ha)⟩

theorem relations (s : I → Sec M ⊤) (h : Coherent R M)
    (hr : Coherent R (SheafOfModules.unit R)) :
    Coherent R (kernel (project s)) := by
  apply coherent_of_mono R (kernel.ι (project s)) _ (tuples_coherent hr)
  apply Thickening.finite_of
  intro p
  obtain ⟨U,i,hp,J,fJ,g,hg,gen⟩ := solved _ _ h s p trivial
  choose t ht using fun j => exists_kernelSection (project s) U (g j) (hg j)
  refine ⟨U,hp,J,fJ,t,?_⟩
  intro W k a x hx
  obtain ⟨V,l,hv,b,hb⟩ := gen W k (kernelInclusion (project s) W a)
    (kernelInclusion_condition (project s) W a) x hx
  refine ⟨V,l,hv,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,?_⟩⟩
  apply kernelInclusion_injective (project s) V
  change action (kernel.ι (project s)) V (lin t (l.trans k) b) = _
  rw [lin_act]
  change lin (fun j => kernelInclusion (project s) U (t j)) _ b =
    kernelInclusion (project s) V (rst _ _ a)
  simp only [ht]
  rw [show kernelInclusion (project s) V (rst _ l a) =
    rst _ l (kernelInclusion (project s) W a) from action_res _ _ _]
  change (∑ j, b j • cut (l.trans k) (g j)) = _
  funext u
  rw [Finset.sum_apply]
  exact hb u

end Oka.Grauert.Presentation
