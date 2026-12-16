module

public import ANNS.ChapterII.ComplexFunctionSheaf
public import ANNS.ChapterI.Partitions

/-! # ANNS II.3.64. A locally finite partition acts as unity even on stalks -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Filter Topology

namespace ANNS.ChapterII

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace FunctionRegularity
open SheafModules
variable {X : TopCat.{u}} (P : FunctionRegularity X)

def evaluate (x : X) : P.sheaf.obj.obj (op ⊤) →+* ℂ where
  toFun a := (show P.ring ⊤ from a).val ⟨x,trivial⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem same_germ {a b : P.sheaf.obj.obj (op ⊤)} {x : X}
    (he : ∀ᶠ y in 𝓝 x, P.evaluate y a = P.evaluate y b) :
    scalarGerm P.sheaf x a = scalarGerm P.sheaf x b := by
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp he
  let W : Opens X := ⟨V,ho⟩
  let i := homOfLE (le_top : W ≤ ⊤)
  apply TopCat.Presheaf.germ_ext P.sheaf.obj W hx i i
  exact Subtype.ext (funext (fun y : W ↦ hv y.property))

theorem outside {a : P.sheaf.obj.obj (op ⊤)} {x : X} {f : X → ℝ}
    (ha : ∀ y, P.evaluate y a = (f y : ℂ)) (hx : x ∉ tsupport f) :
    scalarGerm P.sheaf x a = 0 := by
  have h : scalarGerm P.sheaf x a = scalarGerm P.sheaf x 0 := by
    apply P.same_germ
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    rw [ha,hy,Pi.zero_apply, Complex.ofReal_zero, map_zero]
  exact h.trans (map_zero (TopCat.Presheaf.germ P.sheaf.obj ⊤ x trivial).hom)

variable {ι : Type u} (f : ι → X → ℝ) (a : ι → P.sheaf.obj.obj (op ⊤))

theorem unity_at (ha : ∀ i y, P.evaluate y (a i) = (f i y : ℂ))
    (hl : LocallyFinite (fun i ↦ tsupport (f i))) (hs : ∀ x, ∑ᶠ i, f i x = 1)
    (x : X) : ∃ S : Finset ι,
      (∀ i ∉ S, scalarGerm P.sheaf x (a i) = 0) ∧
      ∑ i ∈ S, scalarGerm P.sheaf x (a i) = 1 := by
  classical
  let S := (hl.point_finite x).toFinset
  have hmem (i : ι) : i ∈ S ↔ x ∈ tsupport (f i) := Set.Finite.mem_toFinset _
  refine ⟨S,fun i hi ↦ P.outside (ha i) (mt (hmem i).mpr hi),?_⟩
  have e : scalarGerm P.sheaf x (∑ i ∈ S, a i) = scalarGerm P.sheaf x 1 := by
    apply P.same_germ
    filter_upwards [hl.eventually_subset (fun i ↦ isClosed_tsupport _) x] with y hy
    have sub : Function.support (fun i ↦ f i y) ⊆ (S : Set ι) :=
      fun i hi ↦ (hmem i).mpr (hy (subset_closure (s := Function.support (f i)) hi))
    have eq := (finsum_eq_sum_of_support_subset _ sub).symm.trans (hs y)
    rw [map_sum,map_one]
    simp_rw [ha]
    rw [← Complex.ofReal_sum,eq,Complex.ofReal_one]
  unfold scalarGerm at *
  rw [map_sum,map_one] at e
  exact e

end FunctionRegularity

end ANNS.ChapterII
