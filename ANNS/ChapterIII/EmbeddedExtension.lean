module

public import ANNS.ChapterIII.BumpSite
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # ANNS III.2.157. Simultaneous ambient representatives on a compact part of a singular chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1780000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping.Support.Embedded

open Set Filter ComplexTangent Plurisubharmonic
open scoped Topology ContDiff
open ANNS.Convexity Jet Strict
variable {n : ℕ} {x y z : H n} {f g : H n → ℝ} {D : Set (H n)}
open Oka.Stein Oka.Grauert Oka.Transfer
open ComplexGeometry Plurisubharmonic.Space Metric
variable {X : Type} [TopologicalSpace X] {A : Functions X} {U W : Opens X}
variable {v : X → ℝ} {p : X}

open scoped Manifold
variable {K L : Set X} {q : X} {a : Patch A p} {r t c d : ℝ}
variable {w : X → ℝ}

abbrev focus (a : Patch A p) (h : q ∈ a.base) : Patch A q :=
  ⟨a.base,h,a.dim,a.j,a.pres⟩

theorem inj (a : Patch A p) : InjOn a.j (a.base : Set X) :=
  fun x hx y hy t => congrArg Subtype.val
    (a.pres.embedding.injective (a₁ := ⟨x,hx⟩) (a₂ := ⟨y,hy⟩) t)

/-- If a function has smooth representatives in the chart at each point
    of a compact set, a single representative on the ambient vector space
    suffices on that entire set. This uses no extension of the inverse chart. -/
theorem extension (k : IsCompact K) (i : K ⊆ a.base)
    (s : CkOn A 2 v K) :
    ∃ g : H a.dim → ℝ, ContDiff ℝ 2 g ∧ ∀ x ∈ K, v x = g (a.j x) := by
  let T (z : H a.dim) := {b : ℝ | ∀ x ∈ K, a.j x = z → v x = b}
  have cv (z) : Convex ℝ (T z) := by
    intro u hu w hw l m _ _ e x hx h
    rw [← hu x hx h,← hw x hx h,← add_smul,e,one_smul]
  have local_data (z : H a.dim) : ∃ D ∈ 𝓝 z, ∃ g : H a.dim → ℝ,
      ContDiffOn ℝ 2 g D ∧ ∀ y ∈ D, g y ∈ T y := by
    by_cases b : z ∈ a.j '' K
    · obtain ⟨x,hx,rfl⟩ := b
      obtain ⟨S,g,o,j,t,u⟩ := (in_any (stable_smooth 2) (focus a (i hx))).mp (s x hx)
      obtain ⟨W,y,b,c⟩ := _root_.mem_nhds_iff.mp u
      have h : IsClosed (a.j '' (K \ W)) :=
        ((k.diff b).image_of_continuousOn
          (a.on_base.mono (sdiff_subset.trans i))).isClosed
      have f : a.j x ∉ a.j '' (K \ W) := by
        rintro ⟨w,⟨hw,l⟩,e⟩
        exact l ((inj a (i hw) (i hx) e).symm ▸ c)
      refine ⟨S ∩ (a.j '' (K \ W))ᶜ,inter_mem (o.mem_nhds j)
        (h.isOpen_compl.mem_nhds f),g,ContDiffOn.mono t inter_subset_left,?_⟩
      rintro _ hy w hw rfl
      have l : w ∈ W := by_contra fun e => hy.2 ⟨w,⟨hw,e⟩,rfl⟩
      exact y l
    have h := (k.image_of_continuousOn (a.on_base.mono i)).isClosed
    exact ⟨_,h.isOpen_compl.mem_nhds b,fun _ => 0,contDiffOn_const,
      fun _ l x hx t => (l ⟨x,hx,t⟩).elim⟩
  obtain ⟨g,hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (𝓘(ℝ,H a.dim)) (n := 2) cv (by
      intro z
      obtain ⟨D,h,g,d,e⟩ := local_data z
      exact ⟨D,h,g,contMDiffOn_iff_contDiffOn.mpr d,e⟩)
  exact ⟨g,contMDiff_iff_contDiff.mp g.contMDiff,fun x hx => hg _ x hx rfl⟩

end ANNS.ChapterIII.Bumping.Support.Embedded

