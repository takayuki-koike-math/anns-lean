module

public import ANNS.ChapterIII.EuclideanHull
public import ANNS.ChapterIII.StrongBall

/-! # ANNS §2.10 and III.2.162. From a smooth plurisubharmonic exhaustion to Cartan A and B -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1610000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}

/-- The weak 1-completeness condition of §2.10, in Euclidean coordinates. -/
def WeakExhaustion (Ω : Opens (H n)) : Prop :=
  ∃ v : H n → ℝ, ContDiffOn ℝ ∞ v Ω ∧ Psh Ω (Plane.ofReal v) ∧
    Exhausts (v ∘ (Subtype.val : Ω → H n))

/-- The strong 1-completeness condition, in the same coordinates. -/
def StrictExhaustion (Ω : Opens (H n)) : Prop :=
  ∃ v : H n → ℝ, ContDiffOn ℝ ∞ v Ω ∧ Strict.StrictOn Ω (Plane.ofReal v) ∧
    Exhausts (v ∘ (Subtype.val : Ω → H n))

theorem StrictExhaustion.weak (h : StrictExhaustion Ω) : WeakExhaustion Ω := by
  obtain ⟨v,s,b,e⟩ := h
  exact ⟨v,s,b.psh,e⟩

theorem WeakExhaustion.strict (h : WeakExhaustion Ω) : StrictExhaustion Ω := by
  obtain ⟨v,k,b,e⟩ := h
  refine ⟨v + Strict.square,k.add Strict.smooth_square.contDiffOn,?_,?_⟩
  · rw [← Strict.shift_real]
    exact fun x hx => (Strict.strict_square Ω x hx).add b Ω.isOpen hx
  · intro c
    refine (e c).of_isClosed_subset isClosed_closure (closure_mono ?_)
    intro x p
    have j : 0 ≤ Strict.square (x.val : H n) :=
      Finset.sum_nonneg (fun i _ => sq_nonneg ‖x.val i‖)
    exact lt_of_le_of_lt (le_add_of_nonneg_right j) p

theorem StrictExhaustion.complete (h : StrictExhaustion Ω) :
    StronglyOneComplete (OkaSpace.euclidean Ω) := by
  obtain ⟨v,k,b,e⟩ := h
  have p := on_domain Ω k b
  exact ⟨v ∘ Subtype.val,fun x u => (Space.CkStrictAt.split (p x u)).1,e,
    fun x u => Space.Extends.mono (p x u) (fun _ _ _ a => ⟨a.1.of_le (by simp),a.2⟩)⟩

theorem WeakExhaustion.stein (h : WeakExhaustion Ω) : SteinSpace (model Ω) :=
  stein_of_complete _ h.strict.complete

theorem WeakExhaustion.convex (h : WeakExhaustion Ω) : DomainConvex Ω :=
  domain_iff_stein.mpr h.stein

/-- III.2.162, using the weak 1-completeness condition of §2.10.
    M is on the original sheaf of III.1.41. -/
theorem domain_of_psh (h : WeakExhaustion Ω) (l : Coherent M) :
    GlobalGeneration M ∧ PositiveVanishing M := domain h.convex l

theorem domain_compact_of_psh (h : WeakExhaustion Ω) (l : Coherent M) :
    CompactGeneration M := domain_compact h.convex l

end ANNS.ChapterIII.Cartan

