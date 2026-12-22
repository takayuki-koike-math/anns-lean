module

public import ANNSUedaBridge.FormalAdicComparison

/-! # ANNS IV.2.18. Reading an intrinsically completed germ at each analytic level -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open Coherence QuotientCoherence
open scoped Classical
namespace FormalPrinciple.Change

variable {R : LocRingSpC} {J D : DefiningIdeal R} {C : Set R.space} {U V : Opens C}
    {x : R.space} {m n : ℕ} {A B : Opens R.space} {p : J.base}

open Tower
namespace FormalSpace
open JetStage

namespace Recompletion

abbrev Small (J : DefiningIdeal R) (p : J.base) (m n : ℕ) :=
  vanishingIdeal J p ^ (m+1) ≤ RingHom.ker (reduction J p n)

abbrev Fiber (J : DefiningIdeal R) (p : J.base) := Limit (vanishingIdeal J p)

def readAt (u : Small J p m n) : Fiber J p →+* Jet (J.atPoint p.val) n :=
  (Ideal.Quotient.lift _ (reduction J p n) (fun _ h => u h)).comp (level _ m)

theorem readAt_rep (u : Small J p m n) {a : Stalk J p} {t : Fiber J p}
    (e : Tower.take _ m a = level _ m t) : readAt u t = reduction J p n a := by
  rw [readAt, RingHom.comp_apply, ← e]
  rfl

theorem readAt_independent {k : ℕ} (u : Small J p m n) (v : Small J p k n) (t : Fiber J p) :
    readAt u t = readAt v t := by
  obtain ⟨s,e⟩ := representative t
  exact (readAt_rep u (representative_compatible e (le_max_left m k))).trans
    (readAt_rep v (representative_compatible e (le_max_right m k))).symm

variable (h : IsComplexSpace R) (hj : J.IsCoherent)
include h hj

def read (p : J.base) (n : ℕ) : Fiber J p →+* Jet (J.atPoint p.val) n :=
  readAt (intrinsic_near h hj p n).choose_spec.self_of_nhds

theorem read_rep (u : Small J p m n) {a : Stalk J p} {t : Fiber J p}
    (e : Tower.take _ m a = level _ m t) : read h hj p n t = reduction J p n a :=
  (readAt_independent _ u t).trans (readAt_rep u e)

theorem read_down (t : Fiber J p) (d : m ≤ n) :
    lower _ d (read h hj p n t) = read h hj p m t := by
  obtain ⟨k,hk⟩ := intrinsic_near h hj p n
  obtain ⟨l,hl⟩ := intrinsic_near h hj p m
  obtain ⟨s,e⟩ := representative t
  rw [read_rep h hj hk.self_of_nhds (representative_compatible e (le_max_left k l)),
      read_rep h hj hl.self_of_nhds (representative_compatible e (le_max_right k l)),
      lower_reduction]

/-- A compatible family of intrinsic jets gives a compatible family
for the original coherent ideal. -/
def flatten (p : J.base) : Fiber J p →+* Model.Fiber J p where
  toFun t := ⟨fun n => read h hj p n t, fun _ _ d => read_down h hj t d⟩
  map_one' := Tower.ext fun _ => map_one (read h hj p _)
  map_zero' := Tower.ext fun _ => map_zero (read h hj p _)
  map_add' _ _ := Tower.ext fun _ => map_add (read h hj p _) _ _
  map_mul' _ _ := Tower.ext fun _ => map_mul (read h hj p _) _ _

theorem flatten_of (a : Stalk J p) :
    flatten h hj p (Tower.of _ a) = (Model.value J p).hom a := by
  apply Tower.ext
  intro n
  obtain ⟨m,t⟩ := intrinsic_near h hj p n
  exact (read_rep h hj t.self_of_nhds (a:=a) (t:=Tower.of _ a) rfl).trans
    (reduction_formula a n)

/-- Backward comparison. If all analytic projections agree, every intrinsic
jet agrees. Each step uses a single finite lift of a high enough order. -/
theorem flatten_injective (p : J.base) : Injective (flatten h hj p) := by
  intro a b e
  apply Tower.ext
  intro n
  obtain ⟨m,r⟩ := intrinsic_near h hj p n
  obtain ⟨s,w⟩ := representative a
  obtain ⟨t,u⟩ := representative b
  let k := max m n
  have d : read h hj p n a = read h hj p n b := congrArg (level _ n) e
  rw [read_rep h hj r.self_of_nhds (representative_compatible w (le_max_left m n)),
    read_rep h hj r.self_of_nhds (representative_compatible u (le_max_left m n))] at d
  have g : s k - t k ∈ RingHom.ker (reduction J p n) := by
    rw [RingHom.mem_ker,map_sub,sub_eq_zero]
    exact d
  rw [← representative_compatible w (le_max_right m n),
    ← representative_compatible u (le_max_right m n)]
  exact Ideal.Quotient.eq.mpr (kernel_intrinsic_le h hj p n g)

end Recompletion

end FormalSpace
end FormalPrinciple.Change
end
end ANNS.ChapterIV.JetTopology
