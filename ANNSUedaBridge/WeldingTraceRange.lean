module

public import ANNSUedaBridge.WeldingInverseGerm

/-! # ANNS III.3.11. The exterior inverse trace covers the circle. -/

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
open ANNS.ChapterIII
variable {L : ℂ → ℂ} {N : WithTop ℕ∞}

theorem covers_circle (e : U.Nonempty) (b : U ⊆ rim) (c : IsClosed U)
    (a : ∀ x ∈ U, ∀ᶠ y in 𝓝[rim] x, y ∈ U) : rim ⊆ U := by
  let V := interior (rimᶜ ∪ U)
  have s : U ⊆ V := by
    intro x hx
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [eventually_nhdsWithin_iff.mp (a x hx)] with z h
    exact or_iff_not_imp_left.mpr fun l => h (not_not.mp l)
  have w : rim ⊆ V ∪ Uᶜ := fun z _ => or_iff_not_imp_right.mpr fun r => s (not_not.mp r)
  obtain ⟨x,hx⟩ := e
  intro y hy
  by_contra l
  obtain ⟨z,hz,g,i⟩ := rim_connected.isPreconnected V Uᶜ isOpen_interior c.isOpen_compl
    w ⟨x,b hx,s hx⟩ ⟨y,hy,l⟩
  exact i ((interior_subset g).resolve_left (not_not.mpr hz))

theorem trace_surj (p : JordanDisk f) (q : Biholomorphic g h ocean (filled f)ᶜ)
    (a : ∀ x ∈ edge f, ConformalUpTo h (filled f)ᶜ x) :
    SurjOn (traceLimit (filled f)ᶜ h) (edge f) rim := by
  have u : (edge f).Nonempty := rim_connected.nonempty.image f
  have b : MapsTo (traceLimit (filled f)ᶜ h) (edge f) rim :=
    fun x hx => ((a x hx).limits p q hx).1
  have c : ContinuousOn (traceLimit (filled f)ᶜ h) (edge f) :=
    fun x hx => ((a x hx).limits p q hx).2
  apply covers_circle (u.image _) b.image_subset (p.loop.compact.image_of_continuousOn c).isClosed
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨L,_,_,_,_,_,_,v⟩ := (a x hx).inverse_at p q hx 0
  filter_upwards [v] with z hz
  exact ⟨L z,hz⟩

end Welding
end
end ANNS.ChapterIII.Dynamics
