module

public import ANNS.ChapterII.RingedExamples
public import ANNS.ChapterII.HolomorphicStalkAtOrigin
public import ANNS.ChapterI.GermValuation

/-! # II.3.98. From the holomorphic structure sheaf to analytic germs -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open ANNS.HolomorphicGerm Functions Filter Topology
open scoped Manifold Classical

namespace Origin
variable {Ω : Opens ℂ} {x : Ω} {U V : Opens (TopCat.of Ω)}

theorem good_iff (g : ℂ → ℂ) (z : Ω) :
    (holomorphic Ω).good (fun y ↦ g y.val) z ↔ DifferentiableAt ℂ g z.val := by
  rw [← mdifferentiableAt_iff_differentiableAt]
  exact (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtypeVal g z).symm

def ambient (s : (holomorphic Ω).ring U) (z : ℂ) : ℂ :=
  if h : ∃ y : U, y.val.val = z then s.val h.choose else 0

theorem ambient_apply (s : (holomorphic Ω).ring U) (y : U) : ambient s y.val.val = s.val y := by
  have h : ∃ w : U, w.val.val = y.val.val := ⟨y,rfl⟩
  rw [ambient,dite_eq_left h,show h.choose = y from Subtype.ext (Subtype.ext h.choose_spec)]

theorem open_image (U : Opens (TopCat.of Ω)) : IsOpen (Subtype.val '' (U : Set Ω)) :=
  Ω.isOpen.isOpenMap_subtypeVal _ U.isOpen

theorem ambient_analytic (hx : x ∈ U) (s : (holomorphic Ω).ring U) :
    AnalyticAt ℂ (ambient s) x.val := by
  have hd : DifferentiableOn ℂ (ambient s) (Subtype.val '' (U : Set Ω)) := by
    rintro _ ⟨z,hz,rfl⟩
    apply DifferentiableAt.differentiableWithinAt
    apply (good_iff _ z).mp
    obtain ⟨V,hv,j,g,hg⟩ := s.property ⟨z,hz⟩
    have hh : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := (hg ⟨z,hv⟩).1
    apply hh.congr_of_eventuallyEq
    filter_upwards [V.isOpen.mem_nhds hv] with y hy
    exact (ambient_apply s ⟨y,j.le hy⟩).trans (hg ⟨y,hy⟩).2.symm
  exact hd.analyticAt ((open_image U).mem_nhds ⟨x,hx,rfl⟩)

theorem ambient_ext (hx : x ∈ U) (s : (holomorphic Ω).ring U) {g : ℂ → ℂ}
    (h : ∀ y : U, s.val y = g y.val.val) : ambient s =ᶠ[𝓝 x.val] g := by
  filter_upwards [(open_image U).mem_nhds (show x.val ∈ Subtype.val '' (U : Set Ω)
    from ⟨x,hx,rfl⟩)] with w hw
  obtain ⟨z,hz,rfl⟩ := hw
  exact (ambient_apply s ⟨z,hz⟩).trans (h ⟨z,hz⟩)

def atOpen (hx : x ∈ U) : (holomorphic Ω).ring U →+* O x.val where
  toFun s := germ (ambient_analytic hx s)
  map_zero' := by
    refine Eq.trans ?_ (germ_zero (c := x.val))
    exact (germ_eq _ _).mpr (ambient_ext hx 0 (fun _ ↦ rfl))
  map_one' := by
    refine Eq.trans ?_ (germ_one (c := x.val))
    exact (germ_eq _ _).mpr (ambient_ext hx 1 (fun _ ↦ rfl))
  map_add' s t := by
    refine Eq.trans ?_ (germ_add (ambient_analytic hx s) (ambient_analytic hx t))
    apply (germ_eq _ _).mpr
    exact ambient_ext hx _ (fun y ↦ (congrArg₂ (· + ·) (ambient_apply s y) (ambient_apply t y)).symm)
  map_mul' s t := by
    refine Eq.trans ?_ (germ_mul (ambient_analytic hx s) (ambient_analytic hx t))
    apply (germ_eq _ _).mpr
    exact ambient_ext hx _ (fun y ↦ (congrArg₂ (· * ·) (ambient_apply s y) (ambient_apply t y)).symm)

theorem atOpen_res (hx : x ∈ U) (i : U ⟶ V) (s : (holomorphic Ω).ring V) :
    atOpen hx ((holomorphic Ω).restrict i s) = atOpen (i.le hx) s :=
  (germ_eq (ambient_analytic hx ((holomorphic Ω).restrict i s)) (ambient_analytic (i.le hx) s)).mpr
    (ambient_ext hx _ (fun y ↦ (ambient_apply s ⟨y.val,i.le y.property⟩).symm))

def toAnalytic (x : Ω) : (holomorphic Ω).presheaf.stalk x ⟶ CommRingCat.of (O x.val) := by
  refine colimit.desc ((OpenNhds.inclusion x).op ⋙ (holomorphic Ω).presheaf)
    ⟨_,⟨fun U ↦ CommRingCat.ofHom (atOpen (x := x) (U := U.unop.val) U.unop.property),?_⟩⟩
  intro A B i
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  exact atOpen_res (x := x) (U := B.unop.val) (V := A.unop.val) B.unop.property i.unop s

theorem toAnalytic_germ (hx : x ∈ U) (s : (holomorphic Ω).ring U) :
    toAnalytic x ((holomorphic Ω).presheaf.germ U x hx s) = germ (ambient_analytic hx s) := by
  have he : (holomorphic Ω).presheaf.germ U x hx ≫ toAnalytic x = CommRingCat.ofHom (atOpen hx) :=
    colimit.ι_desc _ _
  exact ConcreteCategory.congr_hom he s

end Origin
end ANNS.ChapterII.Ringed
