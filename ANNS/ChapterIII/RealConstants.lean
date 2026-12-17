module

public import ANNS.ChapterIII.LocallyConstantZeros
public import ANNS.ChapterIII.RealCycleSheaf
public import ANNS.ChapterII.TransitionExact

/-! # ANNS III.2.22. Embedding the constant sheaf into real smooth functions -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y : TopCat.{0}}
    {n m k : ℕ}

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

open Bidegree Bidegree.WithFrame
open scoped TensorProduct

variable {U T R : Opens X} {p q : ℕ}

open Bidegree.WithFrame.Connection

open OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
attribute [local instance] OrderedCech.has_ext

abbrev RealSections (U : Opens X) := (locallyConstant X ℝ).group U

def extended (c : RealSections U) (x : X) : ℝ := if h : x ∈ U then c.val ⟨x,h⟩ else 0

theorem extended_eq (c : RealSections U) (hx : x ∈ U) : extended c x = c.val ⟨x,hx⟩ :=
  dite_eq_left hx

theorem extended_local (c : RealSections U) (x : X) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, extended c y = extended c x := by
  let u : U := ⟨x,hx⟩
  have h := U.isOpen.isOpenMap_subtypeVal _ (IsLocallyConstant.iff_isOpen_fiber.mp
    (show IsLocallyConstant c.val from c.property) (c.val u))
  filter_upwards [h.mem_nhds (show x ∈ _ from ⟨u,rfl,rfl⟩)] with y hy
  obtain ⟨v,hv,rfl⟩ := hy
  rw [extended_eq c v.property,extended_eq c hx]
  exact hv

def constantZero (U : Opens X) : RealSections U →+ P.RealForms U 0 where
  toFun c := (SmoothReal.of_local (extended_local c)).zeroForm
  map_zero' := by
    apply Subtype.ext
    funext a
    let h : P.SmoothReal U _ := SmoothReal.of_local (extended_local (0 : RealSections U))
    change Connection.scalar _ (h.complex.read a) = 0
    rw [← map_zero (Connection.scalar a.val.domain)]
    apply congrArg
    apply scalar_ext
    intro z hz
    rw [h.complex.read_eq a hz,extended_eq _ (a.property (a.val.from_domain hz))]
    exact Complex.ofReal_zero
  map_add' c d := by
    apply Subtype.ext
    funext a
    let h (t : RealSections U) : P.SmoothReal U _ := SmoothReal.of_local (extended_local t)
    change Connection.scalar _ ((h (c+d)).complex.read a) =
      Connection.scalar _ ((h c).complex.read a) + Connection.scalar _ ((h d).complex.read a)
    rw [← map_add]
    apply congrArg
    apply scalar_ext
    intro z hz
    have hx := a.property (a.val.from_domain hz)
    change _ = ((h c).complex.read a).val z + ((h d).complex.read a).val z
    rw [(h _).complex.read_eq a hz,(h _).complex.read_eq a hz,(h _).complex.read_eq a hz,
      extended_eq _ hx,extended_eq _ hx,extended_eq _ hx]
    exact Complex.ofReal_add _ _

theorem constantZero_eq_real (c : RealSections U) {f : X → ℝ} (hf : P.SmoothReal U f) :
    P.constantZero U c = hf.zeroForm ↔ ∀ x : U, c.val x = f x := by
  change (SmoothReal.of_local (P := P) (extended_local c)).zeroForm = hf.zeroForm ↔ _
  rw [SmoothReal.equal]
  exact ⟨fun h x ↦ (extended_eq c x.property).symm.trans (h x.property),
    fun h _ hx ↦ (extended_eq c hx).trans (h ⟨_,hx⟩)⟩


def constants : GX X ℝ ⟶ P.realSheaf 0 :=
  ⟨{ app := fun U ↦ AddCommGrpCat.ofHom (P.constantZero U.unop)
     naturality := by
       intro U T i
       apply ConcreteCategory.hom_ext
       intro c
       change RealSections U.unop at c
       let d : RealSections T.unop := (GX X ℝ).obj.map i c
       let h : P.SmoothReal U.unop _ := SmoothReal.of_local (extended_local c)
       apply (P.constantZero_eq_real d (h.smaller i.unop.le)).mpr
       exact fun x ↦ (extended_eq c (i.unop.le x.property)).symm }⟩

theorem constants_inj (U : Opens X) : Injective (P.constantZero U) := by
  intro c d h
  apply Subtype.ext
  funext x
  let hd : P.SmoothReal U _ := SmoothReal.of_local (extended_local d)
  exact ((P.constantZero_eq_real c hd).mp h x).trans (extended_eq d x.property)

theorem constants_kernel (v : P.RealForms U 0) (hv : P.realD U 0 v = 0) :
    ∃ c, P.constantZero U c = v := by
  let f (x : U) := realValue v x
  have hf : IsLocallyConstant f := by
    apply IsLocallyConstant.iff_isOpen_fiber.mpr
    intro y
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    filter_upwards [continuous_subtypeVal.continuousAt.eventually
      (realValue_local v hv x.property)] with z hz
    exact hz.trans hx
  refine ⟨⟨f,hf⟩,?_⟩
  exact ((P.constantZero_eq_real _ (realValue_smooth v)).mpr (fun _ ↦ rfl)).trans
    (realValue_zeroForm v)

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
