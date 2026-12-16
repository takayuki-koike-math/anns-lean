module

public import Oka.RelativePairs
public import Oka.SupportDirect

/-! A connecting morphism to the actual first right derived direct image. Its kernel is the sheaf image, including local lifts over the base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Relative
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Cartan Resolution
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {U V W : Opens X} {C : ShortComplex (SheafOfModules.{0} R)}
variable {J : InjectiveResolution C.X₁}
variable {Y : Type} [TopologicalSpace Y] {f : TopCat.of X ⟶ TopCat.of Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)} {D P : Opens Y} {p : Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)


abbrev derived (M : SheafOfModules.{0} R) (q : ℕ) :=
  ((direct σ).rightDerived q).obj M

variable (e : Extension C J)

def delta : push σ C.X₃ ⟶ derived σ C.X₁ 1 :=
  (direct σ).map e.right ≫ Cech.π σ J 1 ≫ (Cech.iso σ J 1).inv

theorem delta_zero (h : C.ShortExact) (s : Sec (push σ C.X₃) D) :
    action (delta σ e) D s = 0 ↔ lifts ((direct σ).map C.g) s := by
  let t : Sec (push σ (syz J 1)) D := action ((direct σ).map e.right) D s
  have he : action (delta σ e) D s = 0 ↔ action (Cech.π σ J 1) D t = 0 := by
    change action (delta σ e) D s = 0 ↔ action _ D (action _ D s) = 0
    rw [delta,← action_comp,← action_comp]
    constructor
    · intro hx
      exact Cech.inj (inferInstanceAs (Mono (Cech.iso σ J 1).inv)) D
        (hx.trans (map_zero _).symm)
    · intro hx
      rw [hx,map_zero]
  rw [he,Cech.quotient_zero]
  have hr (W : Opens Y) (i : W ≤ D) :
      upstairs σ _ W (rst _ i t) =
        action e.right (pre f W) (upstairs σ C.X₃ W (rst _ i s)) := by
    unfold t
    rw [← action_res]
    rfl
  constructor
  · intro hz p hp
    obtain ⟨W,i,hw,hb⟩ := hz p hp
    rw [hr,e.boundary_iff h] at hb
    obtain ⟨v,hv⟩ := hb
    exact ⟨W,i,hw,(upstairs σ C.X₂ W).symm v,hv⟩
  · intro hl p hp
    obtain ⟨W,i,hw,v,hv⟩ := hl p hp
    refine ⟨W,i,hw,?_⟩
    rw [hr,e.boundary_iff h]
    exact ⟨upstairs σ C.X₂ W v,hv⟩

theorem lift_near (h : C.ShortExact) (hp : p ∈ D)
    (hz : p ∉ moduleSupport (derived σ C.X₁ 1)) (s : Sec C.X₃ (pre f D)) :
    ∃ (V : Opens Y) (i : V ≤ D), p ∈ V ∧
      ∃ v, action C.g (pre f V) v = rst _ (pre_le f i) s := by
  obtain ⟨U,hu,hU⟩ := not_not.mp hz
  let J := injectiveResolution C.X₁
  obtain ⟨e⟩ := exists_extension h J
  let i : D ⊓ U ≤ D := inf_le_left
  let x := (upstairs σ C.X₃ D).symm s
  have ht := (delta_zero σ e h (rst _ i x)).mp (hU inf_le_right _)
  obtain ⟨V,k,hv,v,he⟩ := ht p ⟨hp,hu⟩
  rw [rst_rst] at he
  exact ⟨V,k.trans i,hv,upstairs σ C.X₂ V v,he⟩

end Oka.Grauert.Relative
