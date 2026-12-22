module

public import ANNS.ChapterIII.KazamaInverseGenerator

/-! # ANNS III.2.203. Lifting a section on an open set by the first cohomology criterion -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Potentials

set_option backward.defeqAttrib.useBackward true
open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterIII.Bumping CategoryTheory.Abelian
attribute [local instance] has_ext
variable {X : TopCat.{0}} {F G L : AbSheaf X} {U V : Opens X}

abbrev value (d : G ⟶ L) (U : Opens X) : S G.obj U →+ S L.obj U :=
  (d.hom.app (op U)).hom

theorem onto_sections (D : ShortComplex (AbSheaf X)) (hD : D.ShortExact)
    (h : Subsingleton (Along.ambient D.X₁ U 1)) (t : S D.X₃.obj U) :
    ∃ v : S D.X₂.obj U, value D.g U v = t := by
  let p := (sectionsEquiv U _).symm t
  obtain ⟨a,ha⟩ := Ext.covariant_sequence_exact₃ (generator U) hD (Ext.mk₀ p)
    (n₁:=1) rfl (h.elim _ _)
  obtain ⟨v,rfl⟩ := (Ext.mk₀_bijective _ _).2 a
  rw [Ext.mk₀_comp_mk₀] at ha
  have e : v ≫ D.g = p := (Ext.mk₀_bijective _ _).1 ha
  refine ⟨sectionsEquiv U _ v,?_⟩
  exact (sections_naturality U v D.g).symm.trans
    ((congrArg (sectionsEquiv U D.X₃) e).trans ((sectionsEquiv U _).apply_symm_apply t))

theorem lift_on_open (f : F ⟶ G) [Mono f] (d : G ⟶ L) (e : f ≫ d = 0)
    (ker : ∀ W (v : S G.obj W), value d W v = 0 → ∃ a, value f W a = v)
    (h : Subsingleton (Along.ambient F U 1)) (y : S L.obj U)
    (local_preimage : ∀ x : U, ∃ W : Opens X, x.val ∈ W ∧ ∃ (i : W ≤ U) (v : S G.obj W),
      value d W v = res L.obj i y) :
    ∃ v, value d U v = y := by
  choose W hx i v hv using local_preimage
  have hc : U ≤ iSup W := fun x hx' => Opens.mem_iSup.mpr ⟨⟨x,hx'⟩,hx _⟩
  let p := cokernel.π f
  let D := ShortComplex.mk f p (cokernel.condition f)
  have hD : D.ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f))
      (inferInstanceAs (Mono f)) (inferInstanceAs (Epi (cokernel.π f)))
  have compatible : TopCat.Presheaf.IsCompatible (cokernel f).obj W
      (fun x => value p (W x) (v x)) := by
    intro x z
    let j : W x ⊓ W z ≤ W x := inf_le_left
    let k : W x ⊓ W z ≤ W z := inf_le_right
    change res (cokernel f).obj j (p.hom.app _ (v x)) =
      res (cokernel f).obj k (p.hom.app _ (v z))
    rw [← InverseImage.app_res,← InverseImage.app_res]
    change value p _ _ = value p _ _
    rw [← sub_eq_zero,← map_sub]
    obtain ⟨b,hb⟩ := ker _ (res G.obj j (v x) - res G.obj k (v z)) (by
      rw [map_sub]
      change d.hom.app _ _ - d.hom.app _ _ = _
      rw [InverseImage.app_res,InverseImage.app_res]
      change res _ _ (value d _ _) - res _ _ (value d _ _) = _
      rw [hv,hv,res_res,res_res,sub_self])
    rw [← hb]
    change value (f ≫ cokernel.π f) _ b = _
    rw [cokernel.condition]
    rfl
  obtain ⟨s,hs,_⟩ := TopCat.Sheaf.existsUnique_gluing' (cokernel f) W U
    (fun x => homOfLE (i x)) hc _ compatible
  obtain ⟨w,hw⟩ := onto_sections D hD h s
  change value p U w = s at hw
  refine ⟨w,TopCat.Sheaf.eq_of_locally_eq' L W U (fun x => homOfLE (i x)) hc _ _ ?_⟩
  intro x
  have k : value p (W x) (res G.obj (i x) w) = value p (W x) (v x) :=
    (InverseImage.app_res p (i x) w).trans
      ((congrArg (res (cokernel f).obj (i x)) hw).trans (hs x))
  have t := congrArg (value (cokernel.desc f d e) (W x)) k
  change value (cokernel.π f ≫ cokernel.desc f d e) (W x) _ =
    value (cokernel.π f ≫ cokernel.desc f d e) (W x) _ at t
  rw [cokernel.π_desc] at t
  exact (InverseImage.app_res d (i x) w).symm.trans (t.trans (hv x))

end ANNS.ChapterIII.Kazama.Potentials

