module

public import Oka.ForsterPointCriterion

/-! Residual separation of all pairs of distinct points, for every compatible choice of global representatives. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Forster
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein AnalyticSpace ComplexStalk LocalRank
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R} {n d : ℕ} {x : X}

namespace FrameCover
open First
variable (C : FrameCover (unit X) 1 d)

theorem generic_separation (H : IsStein X.A) {J : Type} [Fintype J]
    (e : 2*d < Fintype.card J) :
    ∀ᶠ a : J → C.Parameters in residual _, ∀ s : J → Coeff X.R ⊤,
      (∀ k, C.Represents (a k).val (s k)) →
      Function.Injective (X.A.tuple (fun k => X.T.map ⊤ (s k))) := by
  obtain ⟨u,hu⟩ := C.lift (1 : Coeff X.R ⊤)
  have r (i j : C.T) : Module.finrank ℝ ((C.F i).E × (C.F j).E) < 2 * Fintype.card J := by
    rw [Module.finrank_prod,complex_card,complex_card]
    have hi := C.bound i
    have hj := C.bound j
    omega
  have t (i j : C.T) := (C.pointTest u i j).generic
    ((C.F i).D.isOpen.prod (C.F j).D.isOpen) (r i j)
  filter_upwards [eventually_countable_forall.mpr
    (fun i => eventually_countable_forall.mpr (t i))] with a ha
  intro s hs x y l
  by_contra m
  obtain ⟨i,hi⟩ := C.cover x
  obtain ⟨j,hj⟩ := C.cover y
  obtain ⟨k,hk⟩ := ha i j _ ⟨((C.F i).center hi).property,((C.F j).center hj).property⟩
    (C.detected H hu i j hi hj m)
  exact hk ((C.point_zero hu (hs k) i j hi hj).mpr (congrFun l k))

end FrameCover
end Oka.Grauert.Forster
