module

public import Oka.CechComparison
public import Oka.GrauertDerived

/-! Compare sections of successive syzygies to the homology sheaf of the
pushed resolution. The criterion for zero is local on the base. -/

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



abbrev K (J : InjectiveResolution M) :=
  ((direct σ).mapHomologicalComplex (ComplexShape.up ℕ)).obj J.cocomplex

abbrev sc (J : InjectiveResolution M) (q : ℕ) := (K σ J).sc' (q-1) q (q+1)

abbrev H (J : InjectiveResolution M) (q : ℕ) := (sc σ J q).homology

def arrow (J : InjectiveResolution M) (q : ℕ) : push σ (syz J q) ⟶ (sc σ J q).X₂ :=
  (direct σ).map (inc J q)

theorem arrow_zero (J : InjectiveResolution M) (q : ℕ) :
    arrow σ J q ≫ (sc σ J q).g = 0 := by
  change (direct σ).map (inc J q) ≫ (direct σ).map (d J q) = 0
  rw [← Functor.map_comp,inc_d,Functor.map_zero]

def π (J : InjectiveResolution M) (q : ℕ) : push σ (syz J q) ⟶ H σ J q :=
  (sc σ J q).liftCycles _ (arrow_zero σ J q) ≫ (sc σ J q).homologyπ

theorem as_class (x : Sec (push σ (syz J q)) D) (i : D ≤ P) :
    (Homology.model (sc σ J q) P).cl i (action (arrow σ J q) D x)
      (action_null (arrow_zero σ J q) x) = action (π σ J q) D x := by
  unfold π
  rw [← action_comp]
  change action _ _ (Homology.pick _ _ _) = _
  apply congrArg
  apply Homology.inc_inj
  rw [Homology.inc_pick,action_comp,ShortComplex.liftCycles_i]

theorem lift_class (J : InjectiveResolution M) (q : ℕ) (s : Sec (H σ J q) D) :
    lifts (π σ J q) s := by
  intro p hp
  obtain ⟨W,i,hw,x,hx,e⟩ := (Homology.model (sc σ J q) D).onto le_rfl s p hp
  obtain ⟨z,hz⟩ := inc_of_cycle J q (U := pre f W) x hx
  let w : Sec (push σ (syz J q)) W := z
  change action (arrow σ J q) W w = x at hz
  subst x
  exact ⟨W,i,hw,w,(as_class σ w i).symm.trans e⟩

theorem boundary_iff (x : Sec (push σ (syz J q)) D) :
    Boundary J q (upstairs σ _ D x) ↔
      ∃ y, action (sc σ J q).f D y = action (arrow σ J q) D x := by
  cases q with
  | zero =>
    constructor
    · intro h
      change x = 0 at h
      exact ⟨0,by rw [h,map_zero,map_zero]⟩
    · rintro ⟨y,hy⟩
      have hf : (sc σ J 0).f = 0 := (K σ J).shape 0 0 (by simp)
      rw [hf] at hy
      apply inj (inc_mono J 0) (pre f D)
      rw [map_zero]
      exact hy.symm
  | succ q =>
    change (∃ y, action (proj J q) (pre f D) y = upstairs σ _ D x) ↔ _
    constructor
    · rintro ⟨y,hy⟩
      refine ⟨(upstairs σ (term J q) D).symm y,?_⟩
      change action (d J q) (pre f D) y = action (inc J (q+1)) (pre f D) (upstairs σ _ D x)
      rw [← proj_inc,← action_comp,hy]
    · rintro ⟨y,hy⟩
      refine ⟨upstairs σ _ D y,inj (inc_mono J (q+1)) _ ?_⟩
      rw [action_comp,proj_inc]
      exact hy

theorem quotient_zero (x : Sec (push σ (syz J q)) D) :
    action (π σ J q) D x = 0 ↔ ∀ p ∈ D, ∃ (V : Opens Y) (i : V ≤ D), p ∈ V ∧
      Boundary J q (upstairs σ _ V (rst _ i x)) := by
  rw [← as_class σ x le_rfl,Model.exact]
  unfold lifts
  simp only [boundary_iff]
  constructor <;> intro h p hp
  · obtain ⟨V,i,hv,y,hy⟩ := h p hp
    exact ⟨V,i,hv,y,by rw [action_res,hy]⟩
  · obtain ⟨V,i,hv,y,hy⟩ := h p hp
    exact ⟨V,i,hv,y,by rw [hy,action_res]⟩

theorem global_boundary (x : Sec (push σ (syz J q)) D)
    (h : Boundary J q (upstairs σ _ D x)) : action (π σ J q) D x = 0 := by
  apply (quotient_zero σ x).mpr
  intro p hp
  exact ⟨D,le_rfl,hp,by rw [rst_id]; exact h⟩

end Oka.Grauert.Cech
