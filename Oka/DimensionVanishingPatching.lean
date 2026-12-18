module

public import Oka.DimensionVanishingNear
public import Oka.SerreSupport

/-! A local bound near every compact patch gives a global bound one degree higher. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.DimensionVanishing
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan SiteSections Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M : SheafOfModules.{0} R} {U V W T : Opens X} {K L E F : Set X} {n k : ℕ}
variable (J : InjectiveResolution M)

theorem patch [T2Space X] (hK : IsCompact K)
    (localize : ∀ x ∈ K, ∃ V : Opens X, x ∈ V ∧
      ∀ L : Set X, IsCompact L → L ⊆ V → Near J L n ∧ Near J L (n+1)) :
    Near J K (n+1) := by
  let P : Set X → Prop := fun W => ∀ S, IsCompact S → Near J S (n+1) → Near J (S ∪ W) (n+1)
  suffices h : P K from by simpa using h ∅ isCompact_empty (near_empty _ _)
  refine CompactSoft.patches hK P ?_ ?_ ?_
  · intro S _ a
    rwa [union_empty]
  · intro A B a _ p q S c b
    rw [← union_assoc]
    exact q _ (c.union a) (p _ c b)
  · intro x hx
    obtain ⟨V,i,h⟩ := localize x hx
    refine ⟨V,i,?_⟩
    intro L c l S s r
    have t := s.inter_right c.isClosed
    exact near_union J s c r (h L c l).2 (h _ t (inter_subset_right.trans l)).1

theorem exact_top (h : moduleSupport M ⊆ K) (t : Near J K n) : ExactOn J ⊤ n := by
  intro x hx
  obtain ⟨U,a,i,y,hy⟩ := t ⊤ (subset_univ _) x hx
  let b : Carries M ⊤ U := fun _ _ u => a (h u)
  obtain ⟨z,hz⟩ := Cech.inc_of_cycle J (n+1) x hx
  have hb : Cech.Boundary J (n+1) (rst _ i z) := by
    refine ⟨y,Cech.inj (inc_mono J _) _ ?_⟩
    rw [action_comp,proj_inc,hy,action_res,hz]
  obtain ⟨w,hw⟩ := b.boundary J i hb
  exact ⟨w,by rw [← proj_inc,← action_comp,hw,hz]⟩

theorem carried (h : Carries M U V) (i : V ≤ U) (he : ExactOn J U n) :
    ExactOn J V n := by
  intro x hx
  obtain ⟨z,hz⟩ := Cech.inc_of_cycle J (n+1) x hx
  obtain ⟨w,hw⟩ := h.extend J i z
  obtain ⟨y,hy⟩ := he _ (action_null (inc_d J (n+1)) w)
  refine ⟨rst _ i y,?_⟩
  rw [action_res,hy,← action_res,hw,hz]

theorem vanish (h : moduleSupport M ⊆ K) (t : Near J K n) :
    Subsingleton ((under M).H (n+1)) :=
  vanishing_of_exact J n (exact_top J h t)
end Oka.Grauert.DimensionVanishing
