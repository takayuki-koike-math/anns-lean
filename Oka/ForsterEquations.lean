module

public import Oka.ForsterConditionsGlobal

/-! Selection of d+1 sections with the same common zero locus under arbitrary homogeneous conditions on their germs. -/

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
variable (C : FrameCover (unit X) 1 d) (L : Conditions (unit X))

def scalarTest (i : C.T) : Stein.Test (C.Allowed L) (C.F i).E (C.F i).D where
  eval a z := (a.val i 0).function z
  cont a z hz := by
    let h := (((continuous_apply 0).comp ((continuous_apply i).comp continuous_subtypeVal)).comp
      (continuous_fst (X := C.Allowed L) (Y := (C.F i).E))).prodMk continuous_snd
    exact ((a.val i 0).at_point hz).comp (x := (a,z)) h.continuousAt
  diff a z hz := ((a.val i 0).analytic z hz).differentiableAt
  perturb a b c z hz := BoundedHolomorphic.perturb (a.val i 0) (b.val i 0) c hz

private theorem finite_baire (V K : Type) [TopologicalSpace V] [IsCompletelyMetrizableSpace V]
    [Fintype K] : BaireSpace (K → V) := inferInstance

include C in
theorem same_zeros :
    ∃ s : Fin (d+1) → Coeff X.R ⊤, (∀ k, Conditions.Holds L (s k)) ∧ ∀ x : X,
      (∀ k, X.A.val (X.T.map ⊤ (s k)) x = 0) ↔
      ∀ u : Coeff X.R ⊤, Conditions.Holds L u → X.A.val (X.T.map ⊤ u) x = 0 := by
  let _ := finite_baire (C.Allowed L) (Fin (d+1))
  have h (i : C.T) := (C.scalarTest L i).generic
    (J := Fin (d+1)) (C.F i).D.isOpen (by
      rw [complex_card,Fintype.card_fin]
      have r := C.bound i
      omega)
  obtain ⟨a,ha⟩ := (dense_of_mem_residual (eventually_countable_forall.mpr h)).nonempty
  choose s hs ls using fun k => C.realize_allowed L (a k)
  refine ⟨s,ls,fun x => ⟨?_,fun v k => v (s k) (ls k)⟩⟩
  intro hx u hu
  obtain ⟨b,hb⟩ := C.lift_allowed L hu
  obtain ⟨i,t⟩ := C.cover x
  rw [(C.F i).point_value t (b.val i) u (hb i x t)]
  by_contra ne
  obtain ⟨k,hk⟩ := ha i _ ((C.F i).center t).property
    ⟨b,left_ne_zero_of_mul ne⟩
  exact mul_ne_zero hk (right_ne_zero_of_mul ne)
    (((C.F i).point_value t ((a k).val i) (s k) (hs k i x t)).symm.trans (hx k))

end FrameCover
end Oka.Grauert.Forster
