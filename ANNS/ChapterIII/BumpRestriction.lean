module

public import ANNS.ChapterIII.BumpMayerVietoris
public import ANNS.ChapterIII.BumpSteinCover
public import ANNS.ChapterIII.CoherentSteinLeray
public import ANNS.ChapterII.CechAmbientEquiv

/-! # ANNS III.2.159. Surjections and isomorphisms for finite sequences of Stein bumps -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1650000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Bumping

open ANNS.ChapterII ANNS.ChapterII.OrderedCech
open ANNS.ChapterII.OrderedCech.Comparison
open ANNS.ChapterII.OrderedCech.Comparison.Along
open Oka.Grauert Oka.Stein Set
open ANNS.ChapterIII.SectionTopology
attribute [local instance] has_ext
variable {X : AnalyticSpace} {M : SheafOfModules.{0} X.R}
variable {U V W T : Opens X} {n : ℕ} {ι κ : Type}

/-- A finite sequence of additions of Stein opens with Stein overlaps.
    No manifold or smoothness hypothesis is used in this part of the proof. -/
inductive Bumped {D : Type} [TopologicalSpace D] (A : Functions D) :
    Opens D → Opens D → Prop where
  | refl (U : Opens D) : Bumped A U U
  | add {U V W : Opens D} : Bumped A U V → SteinOpen A W → SteinOpen A (V ⊓ W) →
      Bumped A U (V ⊔ W)

namespace Bumped
variable {D : Type} [TopologicalSpace D] {A : Functions D}
    {P Q S : Opens D}

theorem le (a : Bumped A P Q) : P ≤ Q := by
  induction a with
  | refl => exact le_rfl
  | add _ _ _ i => exact i.trans le_sup_left

theorem trans (a : Bumped A P Q) (b : Bumped A Q S) : Bumped A P S := by
  induction b with
  | refl => exact a
  | add _ u v i => exact i.add u v

theorem step (e : Q = P ⊔ (Q ⊓ S)) (u : SteinOpen A (Q ⊓ S))
    (v : SteinOpen A (P ⊓ S)) : Bumped A P Q := by
  have i : P ≤ Q := le_sup_left.trans_eq e.symm
  have j : P ⊓ (Q ⊓ S) = P ⊓ S := by rw [← inf_assoc,inf_eq_left.mpr i]
  have t := Bumped.add (Bumped.refl P) u (j.symm ▸ v)
  exact e.symm ▸ t

theorem of_sequence (Ω B : ℕ → Opens D) (N : ℕ)
    (e : ∀ j < N, Ω (j+1) = Ω j ⊔ (Ω (j+1) ⊓ B j))
    (h : ∀ j < N, SteinOpen A (Ω (j+1) ⊓ B j))
    (l : ∀ j < N, SteinOpen A (Ω j ⊓ B j)) : Bumped A (Ω 0) (Ω N) := by
  induction N with
  | zero => exact .refl _
  | succ n ih =>
    exact (ih (fun j t => e j (by omega)) (fun j t => h j (by omega))
      (fun j t => l j (by omega))).trans (step (e n (by omega)) (h n (by omega)) (l n (by omega)))
end Bumped

abbrev underlying (M : SheafOfModules.{0} X.R) := (SheafOfModules.toSheaf X.R).obj M

theorem acyclic (m : Oka.AnalyticSheaf.Coherent X.R M) (a : SteinOpen X.A U) (q : ℕ) (p : 0 < q) :
    Subsingleton (Sheaf.H'.{0} (underlying (X := X) M) q U) := by
  let : LocallyCompactSpace U := (AnalyticSpace.OpenPart.space (X := X) U).compact_neighbourhoods
  exact TraceOpen.subsingleton U _ q
    ((Locality.openThick X.T U).theoremB a (Open.coherent U m) p)

variable (m : Oka.AnalyticSheaf.Coherent X.R M)
include m

theorem Bumped.surjective (a : Bumped X.A U V) {q : ℕ} (hq : 0 < q) :
    Function.Surjective (restrictCoh (underlying (X := X) M) a.le q) := by
  induction a with
  | refl =>
    have t : restrictCoh (underlying (X := X) M) (le_refl U) q = 𝟙 _ :=
      ((underlying (X := X) M).cohomologyPresheaf q).map_id (op U)
    rw [t]
    exact Function.surjective_id
  | @add V W a b c ih =>
    intro x
    obtain ⟨y,hy⟩ := ih x
    obtain ⟨z,hz⟩ := onto (acyclic m c q hq) y
    exact ⟨z,(restrictCoh_comp a.le (le_sup_left : V ≤ V ⊔ W) z).trans (by rw [hz,hy])⟩

theorem Bumped.bijective (a : Bumped X.A U V) {q : ℕ} (hq : 1 < q) :
    Function.Bijective (restrictCoh (underlying (X := X) M) a.le q) := by
  refine ⟨?_,a.surjective m (by omega)⟩
  obtain _ | n := q
  · omega
  induction a with
  | refl =>
    have t : restrictCoh (underlying (X := X) M) (le_refl U) (n+1) = 𝟙 _ :=
      ((underlying (X := X) M).cohomologyPresheaf (n+1)).map_id (op U)
    rw [t]
    exact Function.injective_id
  | @add V W a b c ih =>
    intro x y h
    apply one_to_one (acyclic m c n (by omega)) (acyclic m b (n+1) (by omega))
    apply ih
    exact (restrictCoh_comp a.le le_sup_left x).symm.trans (h.trans (restrictCoh_comp a.le le_sup_left y))

end ANNS.ChapterIII.Bumping


