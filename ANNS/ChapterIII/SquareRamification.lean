module

public import ANNS.ChapterIII.SquareFibres
public import ANNS.ChapterIII.BiholomorphicGerm
public import ANNS.ChapterIII.SimplePointManifold

/-! # ANNS III.2.42. Holomorphic local inverses at every nonzero point and failure of local injectivity at zero -/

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

namespace Atlas

variable {A : Atlas X} {B : Atlas Y} {C : Atlas Z} {F : X → Y} {G : Y → Z}
    {x : X} {f g : X → ℂ}
variable {U V W : Opens X} {S T : Set X}

namespace Ramification

namespace Square

open Metric

theorem derivative {w : ℂ} (hw : w ≠ 0) : Function.Bijective (fderiv ℂ sq w) := by
  have hn : (2 : ℕ) * (w ^ (2-1)) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hw)
  have he := (hasStrictDerivAt_pow 2 w).hasStrictFDerivAt_equiv hn
  unfold sq
  rw [he.hasFDerivAt.fderiv]
  exact (ContinuousLinearEquiv.unitsEquivAut ℂ (Units.mk0 _ hn)).bijective

theorem off_zero {w : ℂ} (hw : w ≠ 0) : LocalIso line line sq w := by
  obtain ⟨g,D,E,hd,he,_,_,h⟩ := Biholomorphic.local_inverse (analytic w) (derivative hw)
    (univ_mem) (univ_mem)
  exact ⟨regular w,g,line_iff.mpr (line_good.mpr (h.backward _ he)),
    (h.source.eventually_mem hd).mono fun _ hx ↦ h.left hx,
    (h.target.eventually_mem he).mono fun _ hx ↦ h.right hx⟩

theorem at_zero : ¬ LocalIso line line sq 0 := by
  intro h
  obtain ⟨S,hs,hi⟩ := h.injective_near
  have hn : ∀ᶠ w in 𝓝 (0:ℂ), -w ∈ S :=
    continuous_neg.continuousAt (by simpa using hs)
  have hp : ∀ᶠ w in 𝓝[≠] (0:ℂ), w ≠ 0 := self_mem_nhdsWithin
  obtain ⟨w,hw,hw',hw''⟩ := (hp.and ((show ∀ᶠ w in 𝓝 (0:ℂ), w ∈ S from hs).and hn
    |>.filter_mono nhdsWithin_le_nhds)).exists
  have e := hi hw' hw'' (by simp [sq])
  have he : 2 * w = 0 := by rw [two_mul,← eq_neg_iff_add_eq_zero]; exact e
  exact hw ((mul_eq_zero.mp he).resolve_left two_ne_zero)

theorem unramified : UnramifiedOn line line sq {0}ᶜ :=
  ⟨isClosed_singleton.isOpen_compl,covered,fun w hw ↦ off_zero fun h ↦
    hw (by rw [h]; change sq 0 = 0; simp [sq])⟩

theorem branched : Branched line line sq {0} 2 := by
  refine ⟨regular,is_finite,onto,DoublePoint.submanifold.analytic,?_,?_,?_,unramified,sheets⟩
  · exact Set.singleton_ne_univ (0:ℂ)
  · exact dense_compl_singleton _
  rw [Set.preimage_compl,point_zero]
  exact dense_compl_singleton _

end Square

end Ramification

end Atlas

end ANNS.ChapterIII.ComplexGeometry
