module

public import ANNS.ChapterIII.SamuelDiagramCount

/-! # ANNS III.2.71–72. Normalized columns have the prescribed initial terms -/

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

namespace Axes

theorem normalized_leads {p : Positions (w.diagram o I) k} (ha : a ∈ I)
    (h : ∀ t : Positions (w.diagram o I) k, w.entry t.val.val a =
      if t = p then 1 else 0) : w.Leading o p.val.val a := by
  have e : p.val.val ∈ {s | w.entry s a ≠ 0} := by
    change w.entry p.val.val a ≠ 0
    rw [h p,ite_eq_left rfl]
    exact one_ne_zero
  refine ⟨fun t => e ((w.entry_zero _ _).mpr t),?_⟩
  intro s hs
  let T := {t : Cut ι k | w.entry t.val a ≠ 0}
  obtain ⟨t,ht,r⟩ := exists_min_image T (fun u => key o u.val) (toFinite _) ⟨p.val,e⟩
  have l : w.Leading o t.val a := by
    refine ⟨fun g => ht ((w.entry_zero _ _).mpr g),?_⟩
    intro u hu
    apply (w.entry_zero _ _).mp
    by_contra g
    exact hu.not_ge (r ⟨u,(key_degree o hu).trans t.property⟩ g)
  let q : Positions (w.diagram o I) k := ⟨t,a,ha,l⟩
  have g : q = p := by
    by_contra f
    exact ht ((h q).trans (ite_eq_right f))
  rw [← g] at hs
  exact l.2 s hs

theorem zero_on_pivots (ha : a ∈ I)
    (h : ∀ t : Positions (w.diagram o I) k, w.entry t.val.val a = 0) :
    a ∈ maximalIdeal A ^ (k+1) := by
  apply (w.row_zero _).mp
  by_contra e
  obtain ⟨s,g⟩ := w.initial o (I := I) ⟨a,ha,rfl⟩ e
  exact g (h s)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
