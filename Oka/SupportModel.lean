module

public import Oka.SupportComparison

/-! The model of the direct image furnished by a Leray cover of the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Cech
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R} {I : Type} {Ω Λ Δ : I → Opens X}
variable {U V W : Opens X} {l : List I} {a : I} {n : ℕ}
variable {Y : Type} [TopologicalSpace Y]
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable {D P Q : Opens Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
open Resolution
variable {q : ℕ} {J : InjectiveResolution M}

variable {x y : Sec (sheaf σ M Ω l (q+1)) D} {s t : Sec (push σ (syz J q)) D}



variable {σ}

namespace Represents

theorem class_eq_carried (hc : Carries M (pre f D) (l.toFinset.sup Ω))
    (h : Represents σ J x s) (k : Represents σ J y t)
    (e : x - y ∈ Set.range (action ((tower σ M Ω l).d q) D)) :
    action (π σ J q) D s = action (π σ J q) D t := by
  rw [← sub_eq_zero,← map_sub]
  exact global_boundary σ _ (Link.boundary_carried (h.sub k) hc ((is_bdry σ J _).mpr e))

theorem unique_carried (hc : Carries M (pre f D) (l.toFinset.sup Ω))
    (h : Represents σ J x s) (k : Represents σ J x t) :
    action (π σ J q) D s = action (π σ J q) D t :=
  h.class_eq_carried hc k ⟨0,by rw [map_zero,sub_self]⟩

theorem zero_carried (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R) (J : InjectiveResolution M) (q : ℕ) (hc : Carries M (pre f D) (l.toFinset.sup Ω)) :
    Represents σ J (D := D) (Ω := Ω) (l := l) (q := q) 0 0 := by
  obtain ⟨z,hz⟩ := forward_on_support σ J (q := q) hc 0 (map_zero _)
  have h : Represents σ J (D := D) (Ω := Ω) (l := l) (q := q) 0 z := hz
  simpa only [sub_self] using h.sub h

theorem sum_carried {T : Type} (hc : Carries M (pre f D) (l.toFinset.sup Ω))
    {g : T → Sec (sheaf σ M Ω l (q+1)) D} {z : T → Sec (push σ (syz J q)) D}
    (h : ∀ j, Represents σ J (g j) (z j)) (u : Finset T) :
    Represents σ J (∑ j ∈ u, g j) (∑ j ∈ u, z j) := by
  induction u using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero_carried σ J q hc
  | insert j u hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj]
    exact (h j).add ih

end Represents

variable (J : InjectiveResolution M)

def repOnSupport (hc : Carries M (pre f D) (l.toFinset.sup Ω)) (x : Sec (sheaf σ M Ω l (q+1)) D)
    (hx : action ((tower σ M Ω l).d (q+1)) D x = 0) : Sec (push σ (syz J q)) D :=
  (forward_on_support σ J hc x hx).choose

theorem rep_on_support (hc : Carries M (pre f D) (l.toFinset.sup Ω)) (x : Sec (sheaf σ M Ω l (q+1)) D)
    (hx : action ((tower σ M Ω l).d (q+1)) D x = 0) :
    Represents σ J x (repOnSupport J hc x hx) :=
  (forward_on_support σ J hc x hx).choose_spec


variable (σ)

/-- The auxiliary basis need not be a basis outside the chosen neighbourhood. -/
def model_on_support (J : InjectiveResolution M) (q : ℕ) (basis : Tests P)
    (cover : Carries M (pre f P) (l.toFinset.sup Ω))
    (ha : ∀ {D : Opens Y}, D ≤ P → basis.good D → Leray M Ω (pre f D) l) :
    Model ((tower σ M Ω l).d q) ((tower σ M Ω l).d (q+1)) (H σ J q) P where
  cl i x hx := action (π σ J q) _ (repOnSupport J (cover.mono (pre_le f i) le_rfl) x hx)
  onto := by
    intro D i s p hp
    obtain ⟨V,k,hv,z,hz⟩ := lift_class σ J q s p hp
    obtain ⟨W,j,hw,hg⟩ := basis.small (k.trans i) p hv
    obtain ⟨x,hx,he⟩ := link_backward σ J (q := q) (ha (j.trans (k.trans i)) hg)
      (upstairs σ _ W (rst _ j z))
    have hx' : Represents σ J x (rst _ j z) := he
    refine ⟨W,j.trans k,hw,x,hx,?_⟩
    refine ((rep_on_support J _ x hx).unique_carried (cover.mono (pre_le f ((j.trans k).trans i)) le_rfl) hx').trans ?_
    rw [action_res,hz,rst_rst]
  res := by
    intro V W i k x hx hx'
    rw [← action_res]
    exact (rep_on_support J _ _ hx').unique_carried (cover.mono (pre_le f (k.trans i)) le_rfl)
      ((rep_on_support J _ _ hx).restrict k)
  sum := by
    intro V W T fT i g hg k a h
    let v := cover.mono (pre_le f i) le_rfl
    let w := cover.mono (pre_le f (k.trans i)) le_rfl
    let z (j : T) := repOnSupport J v (g j) (hg j)
    have he : Represents σ J (lin g k a) (lin z k a) :=
      Represents.sum_carried w (g := fun j => a j • rst _ k (g j))
        (z := fun j => a j • rst _ k (z j))
        (fun j => ((rep_on_support J v (g j) (hg j)).restrict k).smul (a j)) Finset.univ
    exact ((rep_on_support J w _ h).unique_carried w he).trans (lin_act (π σ J q) z k a)
  boundary := by
    intro V i x y hx hy e
    let v := cover.mono (pre_le f i) le_rfl
    exact (rep_on_support J v x hx).class_eq_carried v (rep_on_support J v y hy) e
  exact := by
    intro V i x hx
    let v := cover.mono (pre_le f i) le_rfl
    let z := repOnSupport J v x hx
    have e : Represents σ J x z := rep_on_support J v _ hx
    rw [quotient_zero]
    constructor
    · intro h p hp
      obtain ⟨W,k,hw,hb⟩ := h p hp
      obtain ⟨T,j,ht,hg⟩ := basis.small (k.trans i) p hw
      have hb' : Boundary J q (upstairs σ _ T (rst _ (j.trans k) z)) := by
        obtain ⟨y,hy⟩ := (boundary_iff σ (rst _ k z)).mp hb
        apply (boundary_iff σ _).mpr
        exact ⟨rst _ j y,by rw [action_res,hy,action_res,rst_rst,action_res]⟩
      obtain ⟨y,hy⟩ := (is_bdry σ J (rst _ (j.trans k) x)).mp
        (Link.coboundary (e.restrict (j.trans k)) (ha (j.trans (k.trans i)) hg) hb')
      exact ⟨T,j.trans k,ht,y,hy⟩
    · intro h p hp
      obtain ⟨W,k,hw,y,hy⟩ := h p hp
      exact ⟨W,k,hw,Link.boundary_carried (e.restrict k) (cover.mono (pre_le f (k.trans i)) le_rfl)
        ((is_bdry σ J _).mpr ⟨y,hy⟩)⟩

end Oka.Grauert.Cech
