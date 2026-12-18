module

public import Oka.GlobalZerosIndex

/-! An arbitrarily large lower bound on the local exponents of a single principal ideal, prescribed along a discrete sequence of nonisolated points. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.GlobalZeros
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing Stein.Thickening _root_.Oka.Grauert.Nullstellensatz
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {U V W : Opens Y} {p : Y} {E : Set Y}
variable [T2Space Y] [LocallyCompactSpace Y] [SecondCountableTopology Y]
variable (b : Atlas B) (H : IsStein B)

include b H

theorem prescribe_lower (r : ℕ → Y) (hr : Function.Injective r)
    (d : Remmert.Isolated (range r)) (e : ∀ n, r n ∈ limitPoints Y) (m : ℕ → ℕ) :
    ∃ f : B.Global, ∀ n, m n < index (unthick B) b (single f) (r n) := by
  obtain ⟨h,hh⟩ := numbered b H r hr d e
  obtain ⟨f,hf⟩ := simultaneous b H r h (fun n => (hh n).1) (fun n => m n + 1)
  refine ⟨f,fun n => ?_⟩
  obtain ⟨u,hu,k⟩ := hf n
  refine principal_index b f ?_ (hh n).2 hu _ k
  rw [mem_maximal,map_sub,sub_eq_zero,scalar_value,eval_global]
  exact (hh n).1

theorem prescribe_failure (r : ℕ → Y) (hr : Function.Injective r)
    (d : Remmert.Isolated (range r)) (e : ∀ n, r n ∈ limitPoints Y) (m : ℕ → ℕ) :
    ∃ f g : B.Global, (∀ y, B.val f y = 0 → B.val g y = 0) ∧
      ∀ n : ℕ, ¬global B.R (r n) f ∣ global B.R (r n) g ^ m n := by
  obtain ⟨f,hf⟩ := prescribe_lower b H r hr d e m
  obtain ⟨g,hg,h⟩ := attain (unthick B) b (single f) b.scalars H H.structure_coherent d
  refine ⟨f,g,fun y hy => hg y (fun _ => hy),fun n => ?_⟩
  let _ := StalkRing.ring (unthick B) (r n)
  intro hd
  apply (hf n).not_ge
  apply (h ⟨r n,n,rfl⟩ (m n)).mp
  rw [ideal_single]
  exact Ideal.mem_span_singleton.mpr hd

theorem counterexample (h : ¬DiscreteTopology Y) :
    ∃ f g : B.Global, (∀ y, B.val f y = 0 → B.val g y = 0) ∧
      ∀ n : ℕ, ¬f ∣ g ^ n := by
  obtain ⟨r,hr,d,e⟩ := escaping b H h
  obtain ⟨f,g,hg,l⟩ := prescribe_failure b H r hr d e id
  refine ⟨f,g,hg,fun n hn => l n ?_⟩
  rw [id,← map_pow]
  exact map_dvd _ hn
end Oka.Grauert.GlobalZeros
