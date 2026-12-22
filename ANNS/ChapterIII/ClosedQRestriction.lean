module

public import ANNS.ChapterIII.ClosedQCoordinates

/-! # ANNS III.2.152. A transverse Levi correction for a closed complex subspace, including nilpotents -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.QConvexity.Restriction

open ANNS.ChapterII.Ringed ComplexGeometry ComplexGeometry.AnalyticGeometry
open Plurisubharmonic Plurisubharmonic.Space ComplexTangent Set Filter
open Potentials Oka.Stein Oka.Transfer Oka.Grauert
open scoped Topology ContDiff
variable {R T : LocRingSpC} {a : IsComplexSpace R} {b : IsComplexSpace T}
    {x : R.space} {i : R ⟶ T} {U : Opens R.space} {V : Opens T.space}

open Strict
variable {s : Strength} {q : ℕ} {v : T.space → ℝ}

theorem reverse_coordinate (p : ClosedEmbedding.Presentation i)
    (c : Space.Patch (base a) x) (d : Space.Patch (base b) (i.val.base x))
    (j : Fin c.dim) :
    ∃ g : H d.dim → ℂ, AnalyticAt ℂ g (d.j (i.val.base x)) ∧
      ∀ᶠ y in 𝓝 x, c.j y j = g (d.j (i.val.base y)) := by
  obtain ⟨U,h,l,e⟩ := coordinate c j
  obtain ⟨V,k,t,r⟩ := lift_section p l h
  obtain ⟨g,m,z⟩ := express d t k
  refine ⟨g,m,?_⟩
  have w : ContinuousAt i.val.base x := i.val.base.hom.continuous.continuousAt
  filter_upwards [U.isOpen.mem_nhds h,w.eventually z,
    w.eventually (V.isOpen.eventually_mem k)] with y hy ey ky
  exact (e ⟨y,hy⟩).symm.trans ((r ⟨y,ky⟩ hy).trans (ey ky))

/-- The simultaneous ambient maps are inverse only along the embedded source. -/
theorem lifts (p : ClosedEmbedding.Presentation i) (c : Space.Patch (base a) x)
    (d : Space.Patch (base b) (i.val.base x)) :
    ∃ (F : H c.dim → H d.dim) (G : H d.dim → H c.dim), AnalyticAt ℂ F (c.j x) ∧
      AnalyticAt ℂ G (F (c.j x)) ∧ d.j ∘ i.val.base =ᶠ[𝓝 x] F ∘ c.j ∧
      ∀ᶠ y in 𝓝 x, square (defect F G (c.j y)) = 0 := by
  obtain ⟨F,k,w⟩ := c.lift_map (ThickModel.reducedMap a b i) d
  choose g l e using reverse_coordinate p c d
  let G : H d.dim → H c.dim := fun z j => g j z
  have h : AnalyticAt ℂ G (d.j (i.val.base x)) := AnalyticAt.pi l
  have t : d.j (i.val.base x) = F (c.j x) := w.eq_of_nhds
  rw [t] at h
  have r : c.j =ᶠ[𝓝 x] G ∘ (d.j ∘ i.val.base) :=
    (eventually_all.mpr e).mono (fun _ hy => funext hy)
  exact ⟨F,G,k,h,w,defect_zero (r.trans (w.fun_comp G))⟩

theorem restrict_at (a : IsComplexSpace R) (p : ClosedEmbedding.Presentation i)
    (h : At (base b) s q v (i.val.base x)) :
    At (base a) s q (v ∘ i.val.base) x := by
  obtain ⟨c⟩ := patch_exists a x
  obtain ⟨d,S,w,o,j,t,e⟩ := h
  obtain ⟨F,G,hf,hg,hb,hz⟩ := lifts p c d
  have k : F (c.j x) ∈ S :=
    (show d.j (i.val.base x) = F (c.j x) from hb.eq_of_nhds) ▸ j
  obtain ⟨T,l,m,r⟩ := _root_.mem_nhds_iff.mp (hf.eventually_analyticAt.and
    (hf.continuousAt.eventually (hg.eventually_analyticAt.and (o.eventually_mem k))))
  refine ⟨c,T,(w ∘ F) + square ∘ defect F G,m,r,?_,?_⟩
  · intro z y
    obtain ⟨i,j,k⟩ := l y
    exact (t _ k).correct i j
  have y := (e.comp_tendsto (i.val.base.hom.continuous.tendsto x)).trans (hb.fun_comp w)
  filter_upwards [y,hz] with z h u
  exact h.trans (by simp only [Function.comp_apply,Pi.add_apply,u,add_zero])

theorem restrict_on (a : IsComplexSpace R) (p : ClosedEmbedding.Presentation i)
    {W : Set T.space} (h : On (base b) s q v W) :
    On (base a) s q (v ∘ i.val.base) (i.val.base ⁻¹' W) :=
  fun _ j => restrict_at a p (h _ j)

end ANNS.ChapterIII.QConvexity.Restriction
