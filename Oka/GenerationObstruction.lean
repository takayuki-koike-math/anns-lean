module

public import Oka.GenerationSections

/-! The cokernel sheaf measures global lifting on a Stein space. The obstruction of a specified section vanishes if and only if that section lifts, not just when the map is epi. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {M N : SheafOfModules.{0} S}
variable (e : M ⟶ N)

abbrev ontoImage : M ⟶ kernel (cokernel.π e) :=
  kernel.lift _ _ (cokernel.condition e)

theorem image_epi : Epi (ontoImage e) :=
  (ShortComplex.exact_iff_epi_kernel_lift _).mp (ShortComplex.exact_cokernel e)

theorem local_coker {P : Opens Y} (s : Sec N P) :
    lifts e s ↔ action (cokernel.π e) P s = 0 := by
  constructor
  · intro h
    choose U i hu t ht using fun p : P => h p.val p.property
    apply local_eq _ i (fun y hy => ⟨⟨y,hy⟩,hu _⟩)
    intro p
    rw [← action_res,← ht,action_comp,cokernel.condition,rst_zero]
    rfl
  · intro h
    obtain ⟨r,hr⟩ := SiteSections.exists_kernelSection (cokernel.π e) P s h
    intro p hp
    obtain ⟨W,j,hw,t,ht⟩ := epi_lifts _ (image_epi e) P r p hp
    refine ⟨W,j,hw,t,?_⟩
    have v := congrArg (action (kernel.ι (cokernel.π e)) W) ht
    change action (kernel.ι (cokernel.π e)) P r = s at hr
    rw [action_comp,action_res,hr] at v
    rwa [show ontoImage e ≫ kernel.ι (cokernel.π e) = e from kernel.lift_ι _ _ _] at v

variable [T2Space Y] [LocallyCompactSpace Y] [SigmaCompactSpace Y]
variable (D : Thickening S B) (H : IsStein B) (hm : Coherent S M) (hn : Coherent S N)

include D H hm hn

theorem coker (s : Sec N ⊤) :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔ action (cokernel.π e) ⊤ s = 0 := by
  constructor
  · rintro ⟨t,rfl⟩
    rw [action_comp,cokernel.condition]
    rfl
  · intro he
    obtain ⟨x,hx⟩ := SiteSections.exists_kernelSection (cokernel.π e) ⊤ s he
    obtain ⟨t,rfl⟩ := (epi_iff (ontoImage e) D H hm
      (kernel_coherent _ hn (cokernel_coherent e hm.1 hn))).mp (image_epi e) x
    change action (kernel.ι (cokernel.π e)) ⊤ (action (ontoImage e) ⊤ t) = s at hx
    rw [action_comp,show ontoImage e ≫ kernel.ι (cokernel.π e) = e from kernel.lift_ι _ _ _] at hx
    exact ⟨t,hx⟩

theorem by_local (s : Sec N ⊤) :
    (∃ t : Sec M ⊤, action e ⊤ t = s) ↔ lifts e s :=
  (coker e D H hm hn s).trans (local_coker e s).symm
end Oka.Grauert.Generation
