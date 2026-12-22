module

public import ANNSUedaBridge.CompletedPrimitives

/-! # ANNS IV.2.28. Solving the compatibility problem for formal primitives via II.3.119. -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 360000
set_option synthInstance.maxHeartbeats 110000
set_option Elab.async false

open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
namespace JetSystem

variable {I : Type} {T : I → Opens C}

open scoped Line.GlobalJet
open Line.GlobalJet
variable (c : Cycle (completed C) T)

theorem synchronized (hf : ∀ n,FiniteDimensional ℂ (Space C n))
    (h : ∀ n,(level c n).cohomology = 0) :
    ∃ b : ∀ n,Vertices C T n,(∀ n,Primitive c n (b n)) ∧
      ∀ n,lower (Nat.le_succ n) (b (n+1)) = b n := by
  choose a ha using fun n => (level c n).zero_iff_glues.mp (h n)
  choose v hv using fun n => global_gap c (a := a n) (ha n)
    (primitive_lower c (Nat.le_succ n) (b := a (n+1)) (ha _))
  obtain ⟨s,hs⟩ := difference hf v
  refine ⟨fun n => adjust (a n) (s n),fun n => primitive_adjust c (ha n) _,?_⟩
  intro n
  funext i
  apply Subtype.ext
  funext p
  let l := Nat.le_succ n
  have he := hv n i p.val p.property
  rw [← hs n,map_sub,ev_down] at he
  change ev p.val n (s n) - cut p.val l (ev p.val (n+1) (s (n+1))) =
    (a n i).val p - cut p.val l ((a (n+1) i).val p) at he
  change cut p.val l ((a (n+1) i).val p - ev p.val (n+1) (s (n+1))) =
    (a n i).val p - ev p.val n (s n)
  rw [map_sub]
  exact (sub_eq_sub_iff_sub_eq_sub.mp he.symm).symm

theorem pack_primitive {b : ∀ n,Vertices C T n} (hb : ∀ n,Primitive c n (b n))
    (h : ∀ n,lower (Nat.le_succ n) (b (n+1)) = b n) : c.cohomology = 0 := by
  have ht (i : I) (p : T i) (m n : ℕ) (l : m ≤ n) :
      cut p.val l ((b n i).val p) = (b m i).val p := by
    induction l with
    | refl => exact cut_refl _ _
    | @step n hle ih =>
      rw [← cut_comp p.val hle (Nat.le_succ n)]
      change cut p.val hle ((lower (Nat.le_succ n) (b (n+1)) i).val p) = _
      rw [h,ih]
  apply c.zero_iff_glues.mpr
  refine ⟨fun i => ⟨fun p n => (b n i).val p,fun n => (b n i).property,ht i⟩,?_⟩
  intro i j p hi hj
  funext n
  exact hb n i j p hi hj

theorem zero_iff_jet_zero (hf : ∀ n,FiniteDimensional ℂ (Space C n))
    (x : (completed C).HOne) : x = 0 ↔ ∀ n,coefficient C n x = 0 := by
  refine ⟨fun e n => e.symm ▸ map_zero (coefficient C n),?_⟩
  obtain ⟨_,_,a,rfl⟩ := Cycle.represents x
  intro h
  obtain ⟨b,hb,hb'⟩ := synchronized a hf (fun n => (level_class a n).trans (h n))
  exact pack_primitive a hb hb'

end JetSystem
end
end ANNS.ChapterIV.JetTopology
