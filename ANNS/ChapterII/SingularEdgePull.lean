module

public import ANNS.ChapterII.SingularEdgeMap

/-! # ANNS II.3.81. Pullback of locally constant Čech representatives along continuous maps. -/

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

namespace Over
variable (r : Over f U V)

def meetMap (t : Fin (m+1) → κ) : C(↥(meet V t), ↥(meet U (r.index ∘ t))) where
  toFun x := ⟨f x.val, fun i ↦ r.maps (t i) (x.property i)⟩
  continuous_toFun := (f.hom.continuous.comp continuous_subtypeVal).subtype_mk _

def sections (G : Type u) [AddCommGroup G] (m : ℕ) :
    A (GX X G) U m →ₗ[ℤ] A (GX Y G) V m where
  toFun a t := ⟨(a (r.index ∘ t)).val ∘ r.meetMap t,
    IsLocallyConstant.comp_continuous (show IsLocallyConstant (a (r.index ∘ t)).val
      from (a (r.index ∘ t)).property) (r.meetMap t).continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem embed_sections (a : A (GX X G) U m) :
    embed V G m (r.sections G m a) = r.component G 0 m (embed U G m a) := rfl

theorem sections_d (a : A (GX X G) U m) :
    d (GX Y G) V m (r.sections G m a) = r.sections G (m+1) (d (GX X G) U m a) := by
  apply embed_injective
  rw [embed_d,r.embed_sections,r.embed_sections,embed_d,r.component_δ]

theorem axis_sections (a : A (GX X G) U m) :
    (r.total G).ambient (axis U G m a) = axis V G m (r.sections G m a) :=
  (r.total G).ambient_single m 0 (embed U G m a)

def pullClass (a : A (GX X G) U m) (ha : d (GX X G) U m a = 0) :=
  cl (r.sections G m a) (by rw [r.sections_d,ha,map_zero])

theorem pullClass_sub (a b : A (GX X G) U m) (ha : d (GX X G) U m a = 0)
    (hb : d (GX X G) U m b = 0) :
    r.pullClass (a-b) (by rw [map_sub,ha,hb,sub_self]) = r.pullClass a ha - r.pullClass b hb := by
  unfold pullClass
  rw [← cl_sub]
  exact cl_eq_mk _ _ _ _ (map_sub _ _ _)

theorem pullClass_zero (hu : iSup U = ⊤) (a : A (GX X G) U m)
    (ha : d (GX X G) U m a = 0) (hz : cl a ha = 0) : r.pullClass a ha = 0 := by
  cases m with
  | zero =>
    have he := cl_zero_degree hu a ha hz
    have hh := cl_sub (r.sections G 0 a) (r.sections G 0 a)
      (by rw [r.sections_d,ha,map_zero]) (by rw [r.sections_d,ha,map_zero])
    rw [sub_self (cl _ _)] at hh
    exact (cl_eq_mk _ _ _ _ (by rw [he,map_zero,sub_zero])).trans hh
  | succ m =>
    obtain ⟨b,hb⟩ := (cl_zero_iff _ _).mp hz
    apply (cl_zero_iff _ _).mpr
    exact ⟨r.sections G m b, (r.sections_d b).trans (congrArg (r.sections G _) hb)⟩

def onCover (hu : iSup U = ⊤) (G : Type u) [AddCommGroup G] (m : ℕ) :
    Hc (GX X G) U m →+ Hc (GX Y G) V m :=
  descend r.pullClass r.pullClass_sub (r.pullClass_zero hu)

theorem onCover_cl (hu : iSup U = ⊤) (a : A (GX X G) U m) (ha : d (GX X G) U m a = 0) :
    r.onCover hu G m (cl a ha) = cl (r.sections G m a) (by rw [r.sections_d,ha,map_zero]) :=
  value_cl r.pullClass r.pullClass_sub (r.pullClass_zero hu) _ _

theorem onCover_natural (hu : iSup U = ⊤) (hv : iSup V = ⊤) (x : Hc (GX X G) U m) :
    toSingular hv G m (r.onCover hu G m x) = ordinaryPull f G m (toSingular hu G m x) := by
  apply (toTotal hv G m).injective
  rw [toTotal_toSingular,← total_natural r hu hv,toTotal_toSingular]
  obtain ⟨a,ha,rfl⟩ := cl_surj x
  rw [r.onCover_cl,fromCover_cl,fromCover_cl]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact (r.axis_sections a).symm

theorem onCover_comp (s : Over g V W) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (x : Hc (GX X G) U m) :
    (r.comp s).onCover hu G m x = s.onCover hv G m (r.onCover hu G m x) := by
  obtain ⟨a,ha,rfl⟩ := cl_surj x
  rw [onCover_cl,onCover_cl,onCover_cl]
  rfl

end Over

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
