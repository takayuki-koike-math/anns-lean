module

public import ANNS.ChapterII.CechBaseSections

/-! # ANNS II.3.79–81. Inverse-image covers, cochains and refinement with varying abelian sheaves. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 580000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.Comparison.BaseMap

universe u

open HomologicalComplex CategoryTheory.Abelian
attribute [local instance] has_ext enough
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens X} {n m : ℕ}
    {F F' : AbSheaf X} {G G' : AbSheaf Y} {B : AbSheaf Z}

variable (f : Y ⟶ X) (a : F ⟶ (push f).obj G)

def onC (U : ι → Opens X) (n : ℕ) : A F U n →ₗ[ℤ] A G (family f U) n where
  toFun b t := sec f a (meet U t) (b t)
  map_add' _ _ := by funext t; exact map_add _ _ _
  map_smul' _ _ := by funext t; exact map_zsmul _ _ _

theorem onC_apply (b : A F U n) (t : Fin (n+1) → ι) :
    onC f a U n b t = sec f a (meet U t) (b t) := rfl

theorem onC_pull (r : Refinement U V) (b : A F U n) :
    onC f a V n (pull F.obj r n b) = pull G.obj (over f r) n (onC f a U n b) := by
  funext t
  exact sec_res f a (refine_le r t) (b (r.index ∘ t))

theorem d_onC (b : A F U n) :
    d G (family f U) n (onC f a U n b) = onC f a U (n+1) (d F U n b) := by
  funext t
  unfold d
  rw [coboundary_apply,onC_apply,coboundary_apply,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul]
  exact congrArg (fun x ↦ (-1:ℤ)^i.val • x)
    (sec_res f a (meet_le U i.succAbove t) (b (t ∘ i.succAbove))).symm

def restrictComplex (U : ι → Opens X) :
    complex F.obj U ⟶ complex G.obj (family f U) where
  f n := ModuleCat.ofHom (onC f a U n)
  comm' := by
    intro i j hij
    change i + 1 = j at hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    have h := d_onC f a (U := U) (n := i) b
    unfold d at h
    rw [coboundary_eq,coboundary_eq] at h
    exact h

abbrev onCoh (U : ι → Opens X) (n : ℕ) :
    Hc F U n ⟶ Hc G (family f U) n :=
  HomologicalComplex.homologyMap (restrictComplex f a U) n

theorem cl_onC (b : A F U n) (ha : d F U n b = 0) :
    onCoh f a U n (cl b ha) = cl (onC f a U n b) (by rw [d_onC,ha,map_zero]) := by
  have h : d G (family f U) n (onC f a U n b) = 0 := by rw [d_onC,ha,map_zero]
  unfold d at ha h
  rw [coboundary_eq] at ha h
  exact rep_map _ n (restrictComplex f a U) b ha h

theorem onCoh_pull (r : Refinement U V) (z : Hc F U n) :
    onCoh f a V n (onH F.obj r n z) =
      onH G.obj (over f r) n (onCoh f a U n z) := by
  obtain ⟨b,ha,rfl⟩ := cl_surj z
  rw [cl_pull,cl_onC,cl_onC,cl_pull]
  exact cl_eq_mk _ _ _ _ (onC_pull f a r b)


theorem onC_square (b : F' ⟶ (push f).obj G') (k : F ⟶ F') (l : G ⟶ G')
    (h : k ≫ b = a ≫ (push f).map l) (x : A F U n) :
    onC f b U n (cm U k n x) = cm (family f U) l n (onC f a U n x) :=
  funext fun t ↦ sec_square f a b k l h (meet U t) (x t)

theorem onCoh_square (b : F' ⟶ (push f).obj G') (k : F ⟶ F') (l : G ⟶ G')
    (h : k ≫ b = a ≫ (push f).map l) (x : Hc F U n) :
    onCoh f b U n (hm U k n x) = hm (family f U) l n (onCoh f a U n x) := by
  obtain ⟨z,hz,rfl⟩ := cl_surj x
  rw [cl_cm,cl_onC,cl_onC,cl_cm]
  exact cl_eq_mk _ _ _ _ (onC_square f a b k l h z)

theorem augmentation_onC (U : ι → Opens X) (s : S F.obj ⊤) :
    onC f a U 0 (augmentation F U s) = augmentation G (family f U) (sec f a ⊤ s) :=
  funext fun t ↦ sec_res f a (le_top : meet U t ≤ ⊤) s

end ANNS.ChapterII.OrderedCech.Comparison.BaseMap
