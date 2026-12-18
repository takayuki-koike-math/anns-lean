module

public import Oka.LerayBoundaryClasses

/-! Computing a connecting morphism by lifting into the right summand of the horseshoe. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LerayBoundary
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Serre Resolution Canonical CategoryTheory.Category
variable {X : Type} [TopologicalSpace X] {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {C : ShortComplex (SheafOfModules.{0} R)} (e : C.ShortExact)
variable {I : InjectiveResolution C.X₁} {J : InjectiveResolution C.X₃}
variable (T : Horseshoe.Twist C I J)
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)

open Horseshoe

def into (q : ℕ) : syz J q ⟶ (middle T).X q :=
  inc J q ≫ biprod.inr

theorem onto (q : ℕ) : into T q ≫ (right T).f q = inc J q := by
  change (inc J q ≫ biprod.inr) ≫ biprod.snd = _
  rw [assoc,biprod.inr_snd,comp_id]

theorem derivative (q : ℕ) :
    (lift T q ≫ inc I (q+1)) ≫ (left T).f (q+1) =
      into T q ≫ (middle T).d q (q+1) := by
  rw [middle_d,lift_inc]
  change (inc J q ≫ T.t q) ≫ biprod.inl = (inc J q ≫ biprod.inr) ≫ block T q
  apply biprod.hom_ext
  · simp [block_fst,Preadditive.comp_add]
  · simp only [assoc,biprod.inl_snd,comp_zero,block_snd,biprod.inr_snd_assoc]
    exact (inc_d J q).symm

theorem snake (q : ℕ) :
    (Cech.K σ J).liftCycles (Cech.arrow σ J q) (q+1) (by simp) (Cech.arrow_zero σ J q) ≫
      (Cech.K σ J).homologyπ q ≫ (map_exact T (direct σ)).δ q (q+1) rfl =
    (Cech.K σ I).liftCycles ((direct σ).map (lift T q) ≫ Cech.arrow σ I (q+1))
      (q+1+1) (by simp) (by rw [assoc]; erw [Cech.arrow_zero,comp_zero]) ≫
      (Cech.K σ I).homologyπ (q+1) := by
  refine (map_exact T (direct σ)).δ_eq q (q+1) rfl _ (Cech.arrow_zero σ J q)
    ((direct σ).map (into T q)) ?_ _ ?_ (q+1+1) (by simp)
  · change (direct σ).map (into T q) ≫ (direct σ).map ((right T).f q) = _
    rw [← Functor.map_comp,onto]
    rfl
  · change ((direct σ).map (lift T q) ≫ (direct σ).map (inc I (q+1))) ≫
      (direct σ).map ((left T).f (q+1)) =
        (direct σ).map (into T q) ≫ (direct σ).map ((middle T).d q (q+1))
    rw [← Functor.map_comp,← Functor.map_comp,← Functor.map_comp,derivative]
end Oka.Grauert.LerayBoundary
