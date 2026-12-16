module

public import ANNS.ChapterII.SingularEdgeCover

/-! # ANNS II.3.81. The signed total complex is contravariant for maps of covered spaces. -/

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

structure Over (f : Y ⟶ X) (U : ι → Opens X) (V : κ → Opens Y) where
  index : κ → ι
  maps : ∀ j, Set.MapsTo f (V j) (U (index j))

def refinement {V : κ → Opens X} (r : Refinement U V) : Over (𝟙 X) U V :=
  ⟨r.index,fun j _ hx ↦ r.le j hx⟩

namespace Over

variable (r : Over f U V)

def comp (s : Over g V W) : Over (g ≫ f) U W :=
  ⟨r.index ∘ s.index,fun a ↦ (r.maps _).comp (s.maps a)⟩

def part (t : Fin (q+1) → κ) : piece V t ⟶ piece U (r.index ∘ t) where
  app a := TypeCat.ofHom (fun s ↦ ⟨(TopCat.toSSet.map f).app a s.val, by
    have h := s.property
    simp only [intersection,Subfunctor.iInf_obj,Set.mem_iInter] at h ⊢
    intro i
    exact (SmallSingular.mem_inSubset_iff X (sets U (r.index (t i))) a _).mpr
      (fun y ↦ r.maps (t i) ((SmallSingular.mem_inSubset_iff Y (sets V (t i)) a _).mp (h i) y))⟩)
  naturality a b k := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality k) s.val

def component (G : Type u) [AddCommGroup G] (p q : ℕ) :
    Cochain (patches U) G p q →ₗ[ℤ] Cochain (patches V) G p q where
  toFun c t := Integral.SimplicialCochains.pullback G (r.part t) p (c (r.index ∘ t))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem component_δ (a : Cochain (patches U) G p q) :
    r.component G p (q+1) (Integral.CechSimplicial.coboundary (patches U) G p q a) =
      Integral.CechSimplicial.coboundary (patches V) G p q (r.component G p q a) := by
  funext t s
  change Integral.CechSimplicial.coboundary (patches U) G p q a (r.index ∘ t)
    ((r.part t).app _ s) = _
  rw [Integral.CechSimplicial.coboundary_apply,Integral.CechSimplicial.coboundary_apply]
  simp only [Finset.sum_apply, Pi.smul_apply]
  rfl

theorem component_d (a : Cochain (patches U) G p q) :
    r.component G (p+1) q (differential (patches U) G p q a) =
      differential (patches V) G p q (r.component G p q a) := by
  funext t
  exact Integral.SimplicialCochains.pullback_differential G (r.part t) p _

def total (G : Type u) [AddCommGroup G] : Hom (K U G) (K V G) where
  component p q := r.component G q p
  horizontal p q _ := r.component_δ _
  vertical p q c := by
    change r.component G (q+1) p ((-1 : ℤ)^p • differential (patches U) G q p c) =
      (-1 : ℤ)^p • differential (patches V) G q p (r.component G q p c)
    rw [map_smul,r.component_d]

end Over

/-- In universe zero this is the singular pullback used for the universal coefficient theorem. -/
def ordinaryPull (f : Y ⟶ X) (G : Type u) [AddCommGroup G] (m : ℕ) :
    AlgebraicTopology.SingularCohomology X G m →ₗ[ℤ] AlgebraicTopology.SingularCohomology Y G m :=
  (Integral.SimplicialCochains.ordinaryCohomologyEquiv (SmallSingular.singular Y) G m).toLinearMap.comp
    ((Integral.SimplicialCochains.cohomologyPullback G (TopCat.toSSet.map f) m).comp
      (Integral.SimplicialCochains.ordinaryCohomologyEquiv
        (SmallSingular.singular X) G m).symm.toLinearMap)

theorem ordinaryPull_class (f : Y ⟶ X) (a : SC (G := G) (SmallSingular.singular X) m) :
    ordinaryPull f G m (ordinaryClass X G m a) =
      ordinaryClass Y G m (restrict (TopCat.toSSet.map f) m a) := by
  rw [ordinaryPull,ordinaryClass,LinearMap.comp_apply,LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rfl

theorem total_natural (r : Over f U V) (hu : iSup U = ⊤) (hv : iSup V = ⊤)
    (z : AlgebraicTopology.SingularCohomology X G m) :
    (r.total G).totalMap m (toTotal hu G m z) = toTotal hv G m (ordinaryPull f G m z) := by
  obtain ⟨a,rfl⟩ := ordinary_rep z
  rw [ordinaryPull_class,toTotal_class,toTotal_class]
  change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
  congr 1
  apply Subtype.ext
  exact (r.total G).ambient_single 0 m (Integral.CechSimplicial.augmentation (patches U) G m
    (restrict (union (patches U)).ι m a).val)

end ANNS.ChapterII.OrderedCech.TopologicalComparison.SingularEdge
