module

public import ANNS.ChapterIII.SamuelRemainderPrepared

/-! # ANNS III.2.71–72. Elimination modulo later columns and coefficients in the maximal ideal -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1140000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel

open Set IsLocalRing
open scoped Classical nonZeroDivisors
open SurfaceDescent.Curve
variable {A B : Type} [CommRing A] [CommRing B] {D P Q I : Ideal A}
    {a x y : A} {ι σ : Type} {m n k d r : ℕ}
variable {α : ℂ →+* A} {β : ℂ →+* B} {f : A →+* B}
variable {s t u v : Multiset ι} {i j : ι}

variable {J : Ideal B} {b c ε : B} {g g₁ g₂ : Multiset ι → B} {t₀ : Multiset ι → A}
variable {L M N : Submodule B (Multiset ι → B)}
variable {G : σ → Multiset ι → B} {C C₁ : σ → Multiset ι → Prop} {p : σ → Multiset ι}
variable [IsLocalRing B] {o : MonomialOrder ι} {l l₁ l₂ : σ} {g₀ : Multiset ι → B}

def later (o : MonomialOrder ι) (p : σ → Multiset ι) (G : σ → Multiset ι → B)
    (s : Multiset ι) := shiftSpan G (fun i t => key o s < key o (p i+t))

/-- Elimination using columns with a later leading position and terms
whose coefficients already lie in the maximal ideal. -/
def reductions (o : MonomialOrder ι) (p : σ → Multiset ι) (G : σ → Multiset ι → B)
    (s : Multiset ι) :=
  approx (maximalIdeal B) (later o p G s ⊔ maximalIdeal B • pool G)

omit [IsLocalRing B] in
theorem later_mem (G : σ → Multiset ι → B) (e : key o s < key o (p l+t)) :
    push t (G l) ∈ later o p G s :=
  shift_mem _ _ _ e

omit [IsLocalRing B] in
theorem later_push (e : g ∈ later o p G s) (u : Multiset ι) :
    push u g ∈ later o p G (s+u) := by
  apply shift_push e
  intro i t h
  rw [← add_assoc,key_shift]
  exact h

theorem reductions_push (e : g ∈ reductions o p G s) (u : Multiset ι) :
    push u g ∈ reductions o p G (s+u) := by
  apply push_approx e
  intro y h
  obtain ⟨a,v,b,w,rfl⟩ := Submodule.mem_sup.mp h
  rw [map_add]
  exact Submodule.mem_sup.mpr ⟨_,later_push v _,_,push_scale w u (fun _ q => pool_push q u),rfl⟩

theorem reductions_mem (e : g ∈ approx (maximalIdeal B) (maximalIdeal B • pool G)) :
    g ∈ reductions o p G s := approx_mono _ le_sup_right e

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.Marked.Samuel
