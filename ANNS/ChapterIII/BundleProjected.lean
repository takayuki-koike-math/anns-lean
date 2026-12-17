module

public import ANNS.ChapterIII.BundlePresentation

/-! # ANNS III.2.11–13. Holomorphic maps into a bundle in a local frame -/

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

namespace HolBundle

open Atlas Function Matrix Bundle GeometricDescent
open scoped CousinData.Vector Bundle

variable {A : Atlas X} {x : X} {r s t : ℕ}

variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [TopologicalSpace (TotalSpace (H r) V)]

namespace Presentation

variable (P : Presentation A V r)

variable {B : Atlas Y} {f : Y → TotalSpace (H r) V} {y : Y} {i : P.I}

def coeff (i : P.I) (z : TotalSpace (H r) V) := P.read i z.proj z.snd

theorem coeff_apply {z : TotalSpace (H r) V} (hz : z.proj ∈ P.U i) :
    P.coeff i z = (P.e i z).2 := P.read_apply hz z.snd

theorem regular_iff (hy : (f y).proj ∈ P.U i) :
    B.RegularAt P.total f y ↔
      B.RegularAt A (TotalSpace.proj ∘ f) y ∧ B.Good (P.coeff i ∘ f) y := by
  have hv : f y ∈ (P.e i).source := (P.e i).mem_source.mpr hy
  constructor
  · intro hf
    have ht := (P.projection _).comp hf
    have hu := ((P.hol i).forward _ hv).comp hf
    refine ⟨ht,(regular_plain.mp (prod_iff.mp hu).2).congr ?_⟩
    exact (ht.1.eventually ((P.U i).isOpen.eventually_mem hy)).mono
      fun z hz ↦ (P.coeff_apply (z := f z) hz).symm
  · rintro ⟨ht,hc⟩
    have hn : ∀ᶠ z in 𝓝 y, (f z).proj ∈ P.U i :=
      ht.1.eventually ((P.U i).isOpen.eventually_mem hy)
    have he : B.RegularAt (A.prod (plain r)) (P.e i ∘ f) y := by
      apply (ht.pair (regular_plain.mpr hc)).congr
      filter_upwards [hn] with z hz
      exact Prod.ext ((P.e i).proj_toFun _ ((P.e i).mem_source.mpr hz)).symm (P.coeff_apply hz)
    apply (((P.hol i).inverse _ ((P.e i).map_source hv)).comp (F := P.e i ∘ f) he).congr
    exact hn.mono fun z hz ↦ (P.e i).toOpenPartialHomeomorph.left_inv
      ((P.e i).mem_source.mpr hz)

theorem coeff_good {z : TotalSpace (H r) V} (hz : z.proj ∈ P.U i) :
    P.total.Good (P.coeff i) z :=
  ((P.regular_iff (f := id) (y := z) hz).mp (identity P.total z)).2

def Good (s : ∀ x, V x) (x : X) : Prop :=
  A.RegularAt P.total (fun z ↦ ⟨z,s z⟩) x

theorem good_iff {f : ∀ x, V x} (hx : x ∈ P.U i) :
    P.Good f x ↔ A.Good (fun z ↦ P.read i z (f z)) x :=
  (P.regular_iff (f := fun z ↦ ⟨z,f z⟩) (y := x) hx).trans (and_iff_right (identity A x))

theorem good_write {f : X → H r} (hx : x ∈ P.U i) (hf : A.Good f x) :
    P.Good (fun z ↦ P.write i z (f z)) x := by
  apply (P.good_iff hx).mpr
  exact hf.congr (((P.U i).isOpen.eventually_mem hx).mono fun _ h ↦ (P.read_write h _).symm)

end Presentation

end HolBundle


end ANNS.ChapterIII.ComplexGeometry
