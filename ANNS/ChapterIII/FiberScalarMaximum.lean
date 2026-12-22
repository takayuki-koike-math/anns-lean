module

public import ANNS.ChapterIII.FiberProductHol

/-! # ANNS III.2.205. Scalars compatible on a compact connected base are constant -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.FiberExpansion

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6200
open ANNS.ChapterII OrderedCech OrderedCech.Comparison OrderedCech.TopologicalComparison
open Set Function
open scoped Topology
attribute [local instance] OrderedCech.has_ext
open UedaEstimate UedaEstimate.Cech
variable {X : TopCat.{0}} {I J G : Type} [AddCommGroup G]
variable {U : I → Opens X} {V : J → Opens X}
variable {a b : Edges U Torus} {f g : I → X → ℂ}
open Laurent ComplexGeometry Filter
variable {A D : Opens ℂ} {W Z : Opens X} {B : Atlas X} {x : X} {w : ℂ}
variable {F G : X → ℂ → ℂ} {s t : I → X → ℂ → ℂ} {n : ℤ}

theorem scalar_maximum [CompactSpace X] [ConnectedSpace X]
    {v : X → ℂ} (h : ∀ x, B.Good v x) : ∃ c, ∀ x, v x = c := by
  have hv : Continuous v := continuous_iff_continuousAt.mpr (fun x => (h x).continuousAt)
  obtain ⟨p,_,hp⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hv.norm.continuousOn
  have e : IsClopen {x | v x = v p} := by
    refine ⟨isClosed_eq hv continuous_const,isOpen_iff_mem_nhds.mpr ?_⟩
    intro x hx
    change v x = v p at hx
    let a := (B.chart x).e
    have m : x ∈ a.source := B.mem x
    have k : AnalyticAt ℂ (v ∘ a.symm) (a x) := h x
    have d : IsLocalMax (norm ∘ (v ∘ a.symm)) (a x) := by
      apply Eventually.of_forall
      intro y
      simp only [comp_apply,a.left_inv m,hx]
      exact hp (mem_univ (a.symm y))
    have l := Complex.eventually_eq_of_isLocalMax_norm
      (k.eventually_analyticAt.mono fun _ e => e.differentiableAt) d
    filter_upwards [(a.continuousAt m).eventually l,a.eventually_left_inverse m] with y hy ey
    simp only [comp_apply,ey,a.left_inv m,hx] at hy
    exact hy
  exact ⟨v p,fun x => show x ∈ {x | v x = v p} from
    (e.eq_univ ⟨p,rfl⟩).symm ▸ mem_univ x⟩

theorem scalar_constant [CompactSpace X] [ConnectedSpace X]
    (hu : iSup U = ⊤) (hf : Hol B U f)
    (eq : ∀ i j x, x ∈ U i → x ∈ U j → f i x = f j x) :
    ∃ c, ∀ i x, x ∈ U i → f i x = c := by
  have e : ∀ x, ∃ i, x ∈ U i := fun x => Opens.mem_iSup.mp (by rw [hu];trivial)
  choose k hk using e
  let v (x : X) := f (k x) x
  have h (x : X) : B.Good v x := by
    refine (hf (k x) x (hk x)).congr ?_
    filter_upwards [(U (k x)).isOpen.mem_nhds (hk x)] with y hy
    exact eq _ _ y hy (hk y)
  obtain ⟨c,hc⟩ := scalar_maximum h
  exact ⟨c,fun i x hi => (eq i _ x hi (hk x)).trans (hc x)⟩

end ANNS.ChapterIII.FiberExpansion

