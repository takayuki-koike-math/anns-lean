module

public import ANNS.ChapterIII.ProductDescent

/-! # ANNS III.2.15. Gluing open pieces modeled on different complex manifolds. -/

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

namespace Patching

open Atlas

variable {M ι : Type}

/-- Each piece has its own model space. This allows dimensions to vary away
from the center without having to pad the coordinate charts. -/
structure Piece (M : Type) where
  model : TopCat.{0}
  atlas : Atlas model
  e : PartialEquiv M model
  target : IsOpen e.target

namespace Piece

def Compatible (a b : Piece M) : Prop :=
  ∀ y ∈ a.e.target, a.e.symm y ∈ b.e.source →
    (∀ᶠ u in 𝓝 y, a.e.symm u ∈ b.e.source) ∧
    a.atlas.RegularAt b.atlas (b.e ∘ a.e.symm) y

theorem self (a : Piece M) : a.Compatible a := by
  intro y hy _
  refine ⟨(a.target.eventually_mem hy).mono fun _ h ↦ a.e.map_target h,
    (identity a.atlas y).congr ?_⟩
  exact (a.target.eventually_mem hy).mono fun _ h ↦ (a.e.right_inv h).symm

end Piece

structure Cover (M ι : Type) where
  patch : ι → Piece M
  cover : ∀ z, ∃ i, z ∈ (patch i).e.source
  compat : ∀ i j, (patch i).Compatible (patch j)

namespace Cover

variable (D : Cover M ι)

@[instance_reducible] def topology : TopologicalSpace M :=
  TopologicalSpace.generateFrom {s | ∃ i, ∃ t : Set (D.patch i).model,
    IsOpen t ∧ s = (D.patch i).e.source ∩ (D.patch i).e ⁻¹' t}

def space : TopCat.{0} :=
  letI := D.topology
  TopCat.of M

theorem basic (i : ι) {t : Set (D.patch i).model} (ht : IsOpen t) :
    IsOpen[D.topology] ((D.patch i).e.source ∩ (D.patch i).e ⁻¹' t) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨i,t,ht,rfl⟩

theorem source (i : ι) : IsOpen[D.topology] (D.patch i).e.source := by
  let := D.topology
  simpa only [preimage_univ,inter_univ] using D.basic i isOpen_univ

def window (i : ι) : OpenPartialHomeomorph D.space (D.patch i).model := by
  letI := D.topology
  refine {
    toPartialEquiv := (D.patch i).e
    open_source := D.source i
    open_target := (D.patch i).target
    continuousOn_toFun := ?_
    continuousOn_invFun := ?_ }
  · rw [continuousOn_open_iff (D.source i)]
    exact fun _ ht ↦ D.basic i ht
  · apply continuousOn_isOpen_of_generateFrom
    rintro _ ⟨j,t,ht,rfl⟩
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨hy,hj,hv⟩
    obtain ⟨hn,hf⟩ := D.compat i j y hy hj
    exact inter_mem ((D.patch i).target.mem_nhds hy)
      (inter_mem hn (hf.1.preimage_mem_nhds (ht.mem_nhds hv)))

end Cover

end Patching

end ANNS.ChapterIII.ComplexGeometry
