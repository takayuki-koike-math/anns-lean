module

public import ANNSUedaBridge.WeldingShortLine

/-! # ANNS III.3.11. The opposite endpoint of the short normal is an interior point. -/

@[expose] public section
open Set Function TopologicalSpace Filter Metric
open scoped Topology Classical
open ANNS.ChapterIV.Suspension
namespace ANNS.ChapterIII.Dynamics
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1760000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false

namespace Welding
variable {f g h k u v : ℂ → ℂ} {x y z d e μ : ℂ} {r : ℝ} {U V : Set ℂ}

open ANNS.ChapterIII.SmallCycles

open scoped ContDiff
variable {l m n : ℂ → ℂ}

open scoped ComplexConjugate
variable {a b : ℂ}

variable {R δ ε B t : ℝ} {pole : ℝ → ℂ}

variable {P F G : ℂ → ℂ}

variable {s u₀ v₀ : ℝ}

theorem shift_source (a : ℂ) (r : ℝ) : Continuous (fun z => shift z a r) :=
  continuous_id.add continuous_const

theorem JordanDisk.moves (p : JordanDisk f) (h : shift x a r ∉ filled f) :
    ∀ᶠ y in 𝓝 x, shift y a r ∉ domain f :=
  ((shift_source a r).continuousAt.eventually_mem
    (p.precompact.isClosed.isOpen_compl.mem_nhds h)).mono
    fun _ l i => l (image_mono ball_inside i)

theorem JordanDisk.negative (p : JordanDisk f) (hx : x ∈ edge f)
    (hr : 0 < r) (s : ∀ᶠ y in 𝓝 x, Separated f a y r)
    (b : shift x a r ∉ filled f) : shift x a (-r) ∈ domain f := by
  by_contra u
  have w : shift x a (-r) ∉ filled f := by
    intro j
    have e : shift x a (-r) ∈ edge f := by
      rw [← p.frontier,p.open_domain.frontier_eq,p.close]
      exact ⟨j,u⟩
    have v : -r = 0 := s.self_of_nhds (-r) ⟨le_rfl,by linarith⟩ 0
      ⟨neg_nonpos.mpr hr.le,hr.le⟩ e (by rwa [shift_zero])
    linarith
  have q : x ∈ closure (domain f) := by
    rw [p.close]; exact image_mono rim_in hx
  have := mem_closure_iff_nhdsWithin_neBot.mp q
  have c := (s.and ((p.moves w).and (p.moves b))).filter_mono
    (nhdsWithin_le_nhds (s:=domain f))
  obtain ⟨y,⟨j,i,l⟩,m⟩ := (c.and eventually_mem_nhdsWithin).exists
  have t : shift y a 0 ∈ domain f := by rwa [shift_zero]
  obtain ⟨d,hd,e⟩ := p.cross_from_right (neg_nonpos.mpr hr.le) i t
  obtain ⟨k,hk,v⟩ := p.cross hr.le t l
  have eq := j d ⟨hd.1,hd.2.trans hr.le⟩ k ⟨(neg_nonpos.mpr hr.le).trans hk.1,hk.2⟩ e v
  exact p.exclude e (by rw [show d = 0 from le_antisymm hd.2 (eq.symm ▸ hk.1)]; exact t)

end Welding
end
end ANNS.ChapterIII.Dynamics
