module

public import ANNS.ChapterIII.ExhaustionStrip

/-! # ANNS §2.10. Local stabilization of the smooth strict potentials -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Cartan.Smoothing

open ANNS.ChapterII ANNS.ChapterII.Ringed Coherence Set
open ComplexGeometry ComplexGeometry.AnalyticGeometry
open Exhaustion ComplexTangent Plurisubharmonic
open scoped ContDiff Topology
variable {n : ℕ} {Ω : Opens (H n)} {v : H n → ℝ}
variable {M : SheafOfModules.{0} (holomorphicSheaf Ω)}
open Metric Filter Mollifier ANNS
variable {U V K : Set (H n)} {x : H n} {r c d b : ℝ} {f g : H n → ℝ}

theorem Data.sequence (a : Data Ω v) :
    ∃ F : ℕ → H n → ℝ, (∀ j : ℕ, Stage Ω v j (F j)) ∧
    ∀ j : ℕ, EqOn (F (j+1)) (F j) (upto Ω v (j-2)) := by
  let A := fun j : ℕ => {g : H n → ℝ // Stage Ω v j g}
  have e (j : ℕ) (g : A j) : ∃ k : A (j+1), EqOn k.val g.val (upto Ω v (j-2)) := by
    obtain ⟨u,p,q⟩ := g.property.extend a
    exact ⟨⟨u,by simpa using p⟩,q⟩
  let F : (j : ℕ) → A j := Nat.rec (motive := A) ⟨Strict.square,by simpa using first Ω v⟩
    (fun j g => (e j g).choose)
  exact ⟨fun j => (F j).val,fun j => (F j).property,fun j => (e j (F j)).choose_spec⟩

theorem stabilization {F : ℕ → H n → ℝ}
    (k : ∀ j : ℕ, EqOn (F (j+1)) (F j) (upto Ω v (j-2))) :
    ∃ g : H n → ℝ, ∀ j : ℕ, EqOn g (F j) (below Ω v (j-2)) := by
  have e {j m : ℕ} (i : j ≤ m) {x} (h : x ∈ below Ω v (j-2)) : F m x = F j x := by
    induction m, i using Nat.le_induction with
    | base => rfl
    | succ m i ih =>
      have q : v x ≤ (m:ℝ)-2 :=
        (show v x < (j:ℝ)-2 from h.2).le.trans (sub_le_sub (Nat.cast_le.mpr i) le_rfl)
      exact (k m ⟨h.1,q⟩).trans ih
  choose m b using fun x => exists_nat_gt (v x + 2)
  refine ⟨fun x => F (m x) x,fun j x h => ?_⟩
  rcases le_total j (m x) with l|l
  · exact e l h
  · exact (e l (x := x) ⟨h.1,show v x < (m x:ℝ)-2 by linarith [b x]⟩).symm

theorem Data.majorant (a : Data Ω v) :
    ∃ g : H n → ℝ, Good Ω g ∧ ∀ x ∈ Ω, v x ≤ g x := by
  obtain ⟨F,q,s⟩ := a.sequence
  obtain ⟨g,e⟩ := stabilization s
  have t (x) (hx : x ∈ Ω) : ∃ j : ℕ, x ∈ below Ω v (j-2) := by
    obtain ⟨j,h⟩ := exists_nat_gt (v x + 2)
    exact ⟨j,hx,show v x < (j:ℝ)-2 by linarith⟩
  have l (j : ℕ) : below Ω v (j-2) ⊆ below Ω v j := below_mono (by linarith)
  refine ⟨g,good_local ?_,?_⟩
  · intro x hx
    obtain ⟨j,hj⟩ := t x hx
    have o := a.open_below ((j:ℝ)-2)
    exact ⟨_,o,hj,_,(q j).good.mono (l j),Filter.eventually_of_mem (o.mem_nhds hj)
      (fun _ hy => e j hy)⟩
  · intro x hx
    obtain ⟨j,hj⟩ := t x hx
    rw [e j hj]
    exact ((q j).large x (l j hj)).2

theorem Data.strict_exhaustion (a : Data Ω v) : StrictExhaustion Ω := by
  obtain ⟨g,q,h⟩ := a.majorant
  refine ⟨g,q.smooth,q.strict,fun c => (a.exhausts c).of_isClosed_subset
    isClosed_closure (closure_mono ?_)⟩
  exact fun x hx => lt_of_le_of_lt (h x.val x.property) hx

end ANNS.ChapterIII.Cartan.Smoothing

