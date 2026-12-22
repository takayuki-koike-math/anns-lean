module

public import ANNS.ChapterIII.SamuelHeadGap

/-! # ANNS III.2.71–72. How multiplication transports vanishing through a specified initial index -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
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

variable {M : Submodule A (Multiset ι → A)} {o : MonomialOrder ι} {t₀ : Multiset ι → A}

namespace Axes

theorem gap_product (p : w.Leading o s x) (h : w.Above o t y) :
    w.Above o (s+t) (y*x) := by
  intro r hr
  have hr' : r.card ≤ (s+t).card := by
    rcases hr.eq_or_lt with e | e
    · rw [key_inj o e]
    exact key_degree o e
  have step (a : A) (e : w.op r (a*x) ∉ maximalIdeal A) :
      ∃ u : Cut ι t.card, w.Leading o u.val a := by
    apply w.has_leader o
    intro g
    have q : a*x ∈ maximalIdeal A ^ ((s+t).card+1) := by
      rw [Multiset.card_add,add_comm s.card,add_right_comm, pow_add]
      exact Ideal.mul_mem_mul g (w.leading_order o p).1
    exact e (w.test.mp q r hr')
  by_contra e
  let T := {u : Cut ι t.card | key o t < key o u.val ∧
    ∃ a, w.Leading o u.val a ∧ w.op r (a*x) ∉ maximalIdeal A}
  have ne : T.Nonempty := by
    obtain ⟨u,a⟩ := step y e
    exact ⟨u,lt_of_not_ge fun l => a.1 (h _ l),y,a,e⟩
  obtain ⟨u,⟨l,a,b,v⟩,f⟩ := exists_max_image T (fun j => key o j.val) (toFinite _) ne
  obtain ⟨c,hc,q⟩ := w.gap_monomial b
  have j : key o (s+t) < key o (s+u.val) := by
    rw [add_comm s t,add_comm s u.val,key_shift]
    exact l
  have z := (w.leading_scale (w.leading_times p u.val) hc).2 r (lt_of_le_of_lt hr j)
  have n : w.op r ((a-α c*w.monomial u.val)*x) ∉ maximalIdeal A := by
    rw [sub_mul,mul_assoc,← series_value,map_sub,Pi.sub_apply,series_value,series_value,
      Submodule.sub_mem_iff_left _ z]
    exact v
  obtain ⟨i,g⟩ := step _ n
  have d : key o u.val < key o i.val := lt_of_not_ge fun j => g.1 (q _ j)
  exact d.not_ge (f i ⟨l.trans d,_,g,n⟩)

end Axes

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
