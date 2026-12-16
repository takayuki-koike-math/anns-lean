module

public import ANNS.ChapterII.SingularEdgeGlobal

/-! # ANNS II.3.81. Pullback on the Čech colimit is induced by inverse images of open covers. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

namespace ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge

universe u

open scoped Simplicial
open Integral.CechSimplicial Integral.FirstQuadrant
open Comparison
attribute [local instance] OrderedCech.has_ext
variable {X Y Z : TopCat.{u}} {ι κ τ : Type u}
    {U : ι → Opens X} {V : κ → Opens Y} {W : τ → Opens Z}
    {G F : Type u} [AddCommGroup G] [AddCommGroup F] {m n p q : ℕ}

variable {f : Y ⟶ X} {g : Z ⟶ Y}

def preimage (f : Y ⟶ X) (U : ι → Opens X) := (Opens.map f).obj ∘ U
theorem preimage_cover (f : Y ⟶ X) (hu : iSup U = ⊤) : iSup (preimage f U) = ⊤ := by
  unfold preimage
  rw [← Opens.map_iSup,hu]
  rfl

def baseChange (f : Y ⟶ X) (U : ι → Opens X) : Over f U (preimage f U) :=
  ⟨id, fun _ _ h ↦ h⟩

def Over.below (r : Over f U V) : Refinement (preimage f U) V :=
  ⟨r.index, fun j _ hx ↦ r.maps j hx⟩

theorem Over.onCover_base (r : Over f U V) (hu : iSup U = ⊤) (x : Hc (GX X G) U m) :
    r.onCover hu G m x = onH (GX Y G).obj r.below m ((baseChange f U).onCover hu G m x) := by
  obtain ⟨a,ha,rfl⟩ := cl_surj x
  rw [Over.onCover_cl, Over.onCover_cl, cl_pull]
  rfl

def legPull (f : Y ⟶ X) (G : Type u) [AddCommGroup G] (m : ℕ) (hu : iSup U = ⊤) :
    group (GX X G).obj m U ⟶ Global (GX Y G) m :=
  AddCommGrpCat.ofHom ((baseChange f U).onCover hu G m) ≫ leg (GX Y G).obj m (preimage_cover f hu)

theorem legPull_over (r : Over f U V) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (x : Hc (GX X G) U m) :
    legPull f G m hu x = leg (GX Y G).obj m hv (r.onCover hu G m x) := by
  rw [r.onCover_base, leg_apply _ _ (preimage_cover f hu) hv]
  rfl

theorem globalPull_exists (f : Y ⟶ X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    ∃! k : Global (GX X G) m ⟶ Global (GX Y G) m,
      ∀ {ι : Type u} (U : ι → Opens X) (hu : iSup U = ⊤),
        leg (GX X G).obj m hu ≫ k = legPull f G m hu := by
  apply universal
  intro ι κ U V hu hv r
  apply ConcreteCategory.hom_ext
  intro x
  rw [ConcreteCategory.comp_apply]
  let s : Over f U (preimage f V) := ⟨r.index,fun j _ hy ↦ r.le j hy⟩
  change legPull f G m hv (onH (GX X G).obj r m x) = legPull f G m hu x
  rw [legPull_over (baseChange f V) hv (preimage_cover f hv),
    legPull_over s hu (preimage_cover f hv)]
  apply congrArg (leg (GX Y G).obj m (preimage_cover f hv))
  obtain ⟨a,ha,rfl⟩ := cl_surj (F := GX X G) (U := U) (n := m) x
  rw [cl_pull, Over.onCover_cl,Over.onCover_cl]
  rfl

def globalPull (f : Y ⟶ X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Global (GX X G) m ⟶ Global (GX Y G) m := (globalPull_exists f G m).choose

theorem globalPull_leg (r : Over f U V) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (x : Hc (GX X G) U m) :
    globalPull f G m (leg (GX X G).obj m hu x) =
      leg (GX Y G).obj m hv (r.onCover hu G m x) := by
  have e := ConcreteCategory.congr_hom ((globalPull_exists f G m).choose_spec.1 U hu) x
  rw [ConcreteCategory.comp_apply] at e
  exact e.trans (legPull_over r hu hv x)

theorem globalPull_id (x : Global (GX X G) m) : globalPull (𝟙 X) G m x = x := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [globalPull_leg (refinement (.refl D.family)) D.total D.total,over_refine]
  exact leg_apply _ _ _ _ _ _

theorem globalPull_comp (f : Y ⟶ X) (g : Z ⟶ Y) (x : Global (GX X G) m) :
    globalPull (g ≫ f) G m x = globalPull g G m (globalPull f G m x) := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  let a := baseChange f D.family
  let b := baseChange g (preimage f D.family)
  have hv := preimage_cover f D.total
  have hw := preimage_cover g hv
  rw [globalPull_leg (a.comp b) D.total hw,globalPull_leg a D.total hv,
    globalPull_leg b hv hw,Over.onCover_comp a b D.total hv]

theorem natural (f : Y ⟶ X) (x : Global (GX X G) m) :
    comparison Y G m (globalPull f G m x) = ordinaryPull f G m (comparison X G m x) := by
  obtain ⟨D,z,rfl⟩ := global_rep _ _ x
  rw [globalPull_leg (baseChange f D.family) D.total (preimage_cover f D.total),
    comparison_leg,comparison_leg,Over.onCover_natural]

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
