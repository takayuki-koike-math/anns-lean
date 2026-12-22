module

public import ANNS.ChapterIII.FiberNormalFrames
public import ANNS.ChapterIII.FiberPowerDescent

/-! # ANNS III.2.205. Factorization and uniqueness in the chosen unitary frames -/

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

variable {m : ℕ}

theorem powers_equal {v z : ℂ} (e : v^m = z^m)
    (hn : (m:ℤ) ∣ n) : v^n = z^n := by
  obtain ⟨k,rfl⟩ := hn
  rw [zpow_mul,zpow_mul,zpow_natCast,zpow_natCast,e]

theorem Section.of_power (B : Atlas X) (hm : 0 < m) (q : Normalized a m)
    {g : ℂ → ℂ} (h : AnalyticOnNhd ℂ g (powerImage A hm)) :
    Section B a A (fun _ _ w => g (w^m)) := by
  refine ⟨fun _ => ProductHol.of_fiber _ _ ?_,?_⟩
  · exact fun w hw => (h _ (power_mem hm hw)).comp (f := fun z : ℂ => z^m) (analyticAt_id.pow m)
  intro i j x hi hj w _
  rw [mul_pow,q i j x hi hj,one_mul]

variable [CompactSpace X] [ConnectedSpace X]

theorem Section.on_powers (h : Section B a A s) (p : Radial A)
    (hu : iSup U = ⊤) (ha : Closed a) (hord : addOrderOf (classOf hu a ha) = m)
    (i : I) (x : X) (hi : x ∈ U i) (v : ℂ) (hv : v ∈ A) (z : ℂ) (hz : z ∈ A)
    (he : v^m = z^m) : s i x v = s i x z := by
  refine (h.series p i x hi v hv).unique ((h.series p i x hi z hz).congr_fun ?_)
  intro k
  by_cases hk : (m:ℤ) ∣ k
  · rw [powers_equal he hk]
  rw [h.support p hu ha hord hk i x hi,zero_mul,zero_mul]

theorem Section.factor (h : Section B a A s) (p : Radial A) (hu : iSup U = ⊤)
    (ha : Closed a) (hm : 0 < m) (hord : addOrderOf (classOf hu a ha) = m)
    (q : Normalized a m) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (powerImage A hm) ∧
      ∀ i x, x ∈ U i → ∀ w ∈ A, g (w^m) = s i x w := by
  obtain ⟨y⟩ := (inferInstance : Nonempty X)
  obtain ⟨j,hj⟩ := Opens.mem_iSup.mp (show y ∈ iSup U by rw [hu];trivial)
  obtain ⟨g,hg,k⟩ := descend hm ((h.hol j).fiber hj) (h.on_powers p hu ha hord j y hj)
  exact ⟨g,hg,fun i x hi w hw => (k w hw).trans (h.fixed_fiber p hu ha hord q j i y x hj hi hw)⟩

theorem Section.adjusted_factor (h : Section B a A s) (p : Radial A) (hu : iSup U = ⊤)
    (ha : Closed a) (hc : ∀ i, IsConnected (U i : Set X))
    (hm : 0 < m) (hord : addOrderOf (classOf hu a ha) = m) :
    ∃ u : I → Torus, Normalized (adjust a u) m ∧
      ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (powerImage A hm) ∧
        ∀ i x, x ∈ U i → ∀ w ∈ A, g (w^m) = s i x (UedaEstimate.point (u i) * w) := by
  obtain ⟨u,e⟩ := normalize hu hc ha hm (hord ▸ addOrderOf_nsmul_eq_zero _)
  exact ⟨u,e,(h.reframe p u).factor p hu (adjust_closed ha _) hm
    (by rw [adjust_class hu ha,hord]) e⟩

end ANNS.ChapterIII.FiberExpansion
