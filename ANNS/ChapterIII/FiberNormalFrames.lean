module

public import ANNS.ChapterIII.FiberDegreeSupport
public import ANNS.ChapterIII.UedaConnectedGauge

/-! # ANNS III.2.205. Obtaining normalised frames by lifting an actual trivialization of the m-th power -/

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

theorem unitary_root (hm : 0 < m) (z : Torus) : ∃ t : Torus, (m:ℤ) • t = z := by
  obtain ⟨r,rfl⟩ := turn_onto z
  refine ⟨turn (r / m),?_⟩
  have h : (m : ℝ) ≠ 0 := by positivity
  rw [Nat.cast_smul_eq_nsmul,← map_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ h]

theorem value_zero (U : I → Opens X) (i j : I) (x : X) :
    Transition.value (0 : Edges U Torus) i j x = 0 := by
  have e := value_power (0 : Edges U Torus) 0 i j x
  rwa [zero_smul,zero_smul] at e

theorem normalize_from (hm : 0 < m) (v : I → Torus)
    (e : adjust ((m:ℤ) • a) v = 0) :
    ∃ u : I → Torus, (∀ i, (m:ℤ) • u i = v i) ∧ Normalized (adjust a u) m := by
  choose u k using fun i => unitary_root hm (v i)
  refine ⟨u,k,?_⟩
  intro i j x hi hj
  have p := congrArg (fun c => Transition.value c i j x) e
  change Transition.value (adjust _ v) i j x = Transition.value 0 i j x at p
  rw [adjust_value v i j x hi hj,value_power,value_zero] at p
  rw [← zpow_natCast,← transition_power,transition,value_power,adjust_value u i j x hi hj,
    smul_add,smul_sub,k,k,p]
  rfl

theorem normalize (hu : iSup U = ⊤) (hc : ∀ i, IsConnected (U i : Set X))
    (ha : Closed a) (hm : 0 < m) (he : m • classOf hu a ha = 0) :
    ∃ u : I → Torus, Normalized (adjust a u) m := by
  have h : Closed (0 : Edges U Torus) := map_zero _
  obtain ⟨v,e⟩ := adjust_of_equal hu hc (closed_power ha (m:ℤ)) h
    (by rw [class_power hu ha,Nat.cast_smul_eq_nsmul,he,class_zero])
  obtain ⟨u,_,k⟩ := normalize_from hm v e
  exact ⟨u,k⟩

theorem ProductHol.rotate (h : ProductHol B W A F) (p : Radial A) {z : ℂ}
    (hz : ‖z‖ = 1) : ProductHol B W A (fun x w => F x (z*w)) := by
  intro x v hv
  exact (h x (v.1,z*v.2) ⟨hv.1,p.circular hz _ hv.2⟩).comp
    (f := fun w : ComplexTangent.H (B.chart x).dim × ℂ => (w.1,z*w.2)) (analyticAt_fst.prod (analyticAt_const.mul analyticAt_snd))

def reframe (s : I → X → ℂ → ℂ) (u : I → Torus) (i : I) (x : X) (w : ℂ) :=
  s i x (UedaEstimate.point (u i) * w)

theorem Section.reframe (h : Section B a A s) (p : Radial A) (u : I → Torus) :
    Section B (adjust a u) A (FiberExpansion.reframe s u) := by
  refine ⟨fun i => (h.hol i).rotate p (point_norm (u i)),?_⟩
  intro i j x hi hj w hw
  unfold FiberExpansion.reframe
  rw [← mul_assoc,← adjust_compatible a u i j x hi hj,mul_assoc]
  exact h.comp i j x hi hj _ (p.circular (point_norm _) _ hw)

end ANNS.ChapterIII.FiberExpansion

