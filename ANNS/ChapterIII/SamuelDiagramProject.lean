module

public import ANNS.ChapterIII.SamuelDiagramBasic

/-! # ANNS III.2.71–72. Injective projection to pivot derivatives -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2280000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable [IsLocalRing A] [IsNoetherianRing A] [Fintype ι]
variable (w : Axes α ι)
variable (o : MonomialOrder ι)

abbrev Positions (D : Set (Multiset ι)) (k : ℕ) := {s : Cut ι k // s.val ∈ D}

namespace Axes

def project (I : Ideal A) (k : ℕ) : w.rows I k →ₗ[ℂ] (Positions (w.diagram o I) k → ℂ) where
  toFun := fun a s => a.val s.val
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl

theorem initial {b : Cut ι k → ℂ} (hb : b ∈ w.rows I k) (e : b ≠ 0) :
    ∃ s : Positions (w.diagram o I) k, b s.val ≠ 0 := by
  have h : {s | b s ≠ 0}.Nonempty := by
    obtain ⟨s,u⟩ := Function.ne_iff.mp e
    exact ⟨s,u⟩
  obtain ⟨s,hs,r⟩ := exists_min_image _ (fun t : Cut ι k => key o t.val) (toFinite _) h
  refine ⟨⟨s,?_⟩,hs⟩
  obtain ⟨a,ha,rfl⟩ := w.mem_rows.mp hb
  refine ⟨a,ha,fun e => hs ((w.entry_zero _ _).mpr e),?_⟩
  intro t ht
  apply (w.entry_zero _ _).mp
  by_contra g
  exact ht.not_ge (r ⟨t,(key_degree o ht).trans s.property⟩ g)

theorem injective (I : Ideal A) (k : ℕ) : Function.Injective (w.project o I k) := by
  apply LinearMap.ker_eq_bot.mp
  apply bot_unique
  intro b e
  rw [Submodule.mem_bot]
  apply Subtype.ext
  by_contra h
  obtain ⟨s,hs⟩ := w.initial o b.property h
  exact hs (congrFun (LinearMap.mem_ker.mp e) s)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
