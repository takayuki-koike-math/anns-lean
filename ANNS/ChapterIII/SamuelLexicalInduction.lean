module

public import ANNS.ChapterIII.SamuelLexicalLimit

/-! # ANNS III.2.71–72. Well-foundedness of improvement at fixed ambient dimension -/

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

open Filter Topology
variable [Fintype ι] {D G : Set (Multiset ι)} {N : ℕ → Set (Multiset ι)}
variable {H : ℕ → ℕ}
variable {P₁ P₂ P₃ : ℕ → ℕ}

theorem no_improving_sequence (h : ∀ j, IsUpperSet (N j))
    (t : ∀ j, Better (counts (N (j+1))) (counts (N j))) : False := by
  obtain ⟨D,f,l,e⟩ := diagonal_subsequence N
  obtain ⟨i,u⟩ := (e.contains fun j => h _).exists
  have a (k : ℕ) : AtLeast (counts D) (counts (N k)) := by
    apply e.lower
    filter_upwards [eventually_ge_atTop k] with j hj
    change AtLeast (counts (N (f j))) (counts (N k))
    have q : k ≤ f j := hj.trans (l.id_le _)
    exact Nat.le_induction (motive := fun n _ => AtLeast (counts (N n)) (counts (N k)))
      (AtLeast.pointwise le_rfl) (fun n _ ih => ((t n).strict ih).weaken) _ q
  have b := (a (f i+1)).strict (t (f i))
  exact (not_lt_of_ge (AtLeast.pointwise (counts_mono u))) b

/-- Rank profiles which can be represented by diagrams in the fixed dimension. -/
def Realized (ι : Type) [Fintype ι] (H : ℕ → ℕ) := (family ι H).Nonempty

theorem better_wf (ι : Type) [Fintype ι] :
    WellFounded (fun u v : {H // Realized ι H} => Better u.val v.val) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨f,e⟩
  choose N h using fun j => (f j).property
  apply no_improving_sequence (N := N) (fun j => (h j).1)
  intro j
  rw [(h _).2,(h _).2]
  exact e j

theorem Realized.induction {C : (ℕ → ℕ) → Prop} (r : Realized ι H)
    (step : ∀ V, Realized ι V → (∀ U, Realized ι U → Better U V → C U) → C V) :
    C H :=
  (better_wf ι).induction (C := fun t => C t.val) ⟨H,r⟩
    (fun a ih => step a.val a.property fun U h b => ih ⟨U,h⟩ b)

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
