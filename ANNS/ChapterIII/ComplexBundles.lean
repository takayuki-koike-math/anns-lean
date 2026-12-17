module

public import ANNS.ChapterIII.ProductDescent

/-! # ANNS III.2.3(iv). A holomorphic bundle atlas on the total space -/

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

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}

open Bundle Atlas

namespace BundleAtlas

variable {ι : Type} {proj : Z → X} (A : Atlas X) (B : Atlas Y)
    (t : ι → Trivialization Y proj) (c : ∀ p, ∃ i, p ∈ (t i).baseSet)

def Holomorphic : Prop :=
  ∀ i j, Descent.Compatible (A.prod B) (t i).toOpenPartialHomeomorph (t j).toOpenPartialHomeomorph

def localProduct (p : Z) := (t (c (proj p)).choose).toOpenPartialHomeomorph

theorem covers (p : Z) : p ∈ (localProduct t c p).source :=
  (t _).mem_source.mpr (c (proj p)).choose_spec

variable (h : Holomorphic A B t)

def atlas (h : Holomorphic A B t) : Atlas Z :=
  Descent.atlas (A.prod B) (localProduct t c) (covers t c)
    (fun p q ↦ h (c (proj p)).choose (c (proj q)).choose)

theorem trivialization (i : ι) {z : Z} (hz : z ∈ (t i).source) :
    (atlas A B t c h).RegularAt (A.prod B) (t i) z :=
  Descent.forward _ _ _ _ (u := (t i).toOpenPartialHomeomorph)
    (fun p ↦ h (c (proj p)).choose i) hz

theorem trivialization_inv (i : ι) {y : X × Y} (hy : y ∈ (t i).target) :
    (A.prod B).RegularAt (atlas A B t c h) (t i).toOpenPartialHomeomorph.symm y := by
  let u := (t i).toOpenPartialHomeomorph
  have hb := Descent.backward (A.prod B) (localProduct t c) (covers t c)
    (fun p q ↦ h (c (proj p)).choose (c (proj q)).choose) (u := u)
    (fun p ↦ h i (c (proj p)).choose) (u.map_target hy)
  rw [u.right_inv hy] at hb
  exact hb

theorem projection : (atlas A B t c h).Regular A proj := by
  intro z
  obtain ⟨i,hi⟩ := c (proj z)
  have hz := (t i).mem_source.mpr hi
  apply ((Atlas.fst A B (t i z)).comp (trivialization A B t c h i hz)).congr
  filter_upwards [(t i).open_source.mem_nhds hz] with w hw
  exact (t i).proj_toFun w hw

theorem pure (ha : A.Pure n) (hb : B.Pure m) : (atlas A B t c h).Pure (n+m) :=
  fun z ↦ prod_pure ha hb (localProduct t c z z)

theorem example_2_3_bundle [T2Space Z] [SecondCountableTopology Z] :
    IsComplexManifold (atlas A B t c h).object ∧ (atlas A B t c h).Regular A proj :=
  ⟨(atlas A B t c h).manifold,projection A B t c h⟩

end BundleAtlas

end ANNS.ChapterIII.ComplexGeometry
