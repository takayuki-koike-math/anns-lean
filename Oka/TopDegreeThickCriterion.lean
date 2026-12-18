module

public import Oka.TopDegreeRecovery

/-! Simultaneous specialization is an isomorphism precisely at the two-level numerical test on a set covering the support. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.TopDegree
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 140000
open Transfer Stein AnalyticSheaf AnalyticSpace ComplexStalk StalkRing
variable {W X Y Z : AnalyticSpace} {j : W ⟶ X} {g : W ⟶ Z} {f : X ⟶ Y} {k : Z ⟶ Y}
variable {L M P : SheafOfModules.{0} X.R} {N A B : SheafOfModules.{0} Y.R} {q : ℕ}

open AnalyticDimension
variable {n d : ℕ} {y : Y} {E : Set Y}
variable (S : IsStein Y.A) (h : ProperSupport f.base M) (m : Coherent X.R M)
variable (t : Remmert.Isolated E)
variable (b : ∀ y ∈ E, Bounded X.A (moduleSupport M ∩ Fiber f.base y) q)

include S h m t b

theorem recovery_iff (r : E → ℕ) :
    Function.Bijective (toThick f M q r) ↔
      moduleSupport ((image f q).obj M) ⊆ E ∧
      ∀ y : E, thickDimension f M q y.val (r y) = thickDimension f M q y.val (r y + 1) := by
  have l (y : E) := (stable_iff h m (b y y.property) (n := r y)).trans
    (thick_bijective h m (b y y.property))
  constructor
  · intro a
    have i := support_of_injective S h m t b r a.1
    exact ⟨i,fun y => (l y).mpr ((injective_iff S h m t b r i).mp a.1 y)⟩
  · rintro ⟨i,d⟩
    exact ⟨(injective_iff S h m t b r i).mpr (fun y => (l y).mp (d y)),
      thick_interpolate S h m t b r⟩

theorem recovery (r : E → ℕ) (i : moduleSupport ((image f q).obj M) ⊆ E)
    (l : ∀ y : E, Module.finrank ℂ (G Y.scalars ((image f q).obj M) y.val) ≤ r y+1) :
    Function.Bijective (toThick f M q r) := by
  apply (recovery_iff S h m t b r).mpr
  refine ⟨i,fun y => (stable_iff h m (b y y.property)).mpr ?_⟩
  exact stabilized h m (b y y.property)
    ((DiscreteSupport.finite_iff (on_support f h m q)).mp (finite_stalk h m i t y.val)) (l y)

theorem exists_recovery :
    (∃ r : E → ℕ, Function.Bijective (toThick f M q r)) ↔
      moduleSupport ((image f q).obj M) ⊆ E :=
  ⟨fun ⟨r,p⟩ => ((recovery_iff S h m t b r).mp p).1,fun i =>
    ⟨fun y => Module.finrank ℂ (G Y.scalars ((image f q).obj M) y.val),
      recovery S h m t b _ i (fun _ => Nat.le_succ _)⟩⟩

theorem later {r s : E → ℕ} (e : Function.Bijective (toThick f M q r)) (l : r ≤ s) :
    Function.Bijective (toThick f M q s) := by
  obtain ⟨i,d⟩ := (recovery_iff S h m t b r).mp e
  exact (recovery_iff S h m t b s).mpr ⟨i,fun y =>
    (stable_iff h m (b y y.property)).mpr (stable_later h m (b y y.property)
      ((stable_iff h m (b y y.property)).mp (d y)) (l y))⟩
end Oka.Grauert.AnalyticSpace.TopDegree
