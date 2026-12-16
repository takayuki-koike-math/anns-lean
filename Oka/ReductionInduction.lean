module

public import Oka.ReductionGraded

/-! For support proper over the base, a finite number of nilpotent layers at one fibre suffices in every degree. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Reduction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf Stein
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {f : TopCat.of X ⟶ TopCat.of Y} {V W : Opens Y}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {T : Thickening R A} {D : Thickening S B} {g : Map A B f}
variable (u : Layers.Lift T D g)
variable {M N : SheafOfModules.{0} R} {L : SheafOfModules.{0} S}

open Layers Locality
variable (M) (q : ℕ) (p : Y)


theorem terminal_near (T : Thickening R A) {K : Set X} (hc : IsCompact K) :
    ∃ n : ℕ, ∀ k ≥ n, ∀ x ∈ K, x ∉ moduleSupport (T.layer M k) := by
  choose W hw d hd using T.nil
  obtain ⟨t,ht⟩ := hc.elim_finite_subcover (fun x => (W x : Set X)) (fun x => (W x).isOpen)
    (fun x _ => mem_iUnion.mpr ⟨x,hw x⟩)
  refine ⟨t.sup d,?_⟩
  intro k hk x hx he
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (ht hx)
  apply he
  refine ⟨W y,hxy,?_⟩
  intro V i s
  have h := T.kills_res (hd y) i
  rw [map_one] at h
  simpa only [one_smul] using T.annihilate h ((Finset.le_sup hy).trans hk) s

variable [T2Space Y] [LocallyCompactSpace Y] (hf : ProperSupport f M)

include hf in
theorem terminal_image :
    ∃ n : ℕ, ∀ k ≥ n, ∀ i, p ∉ moduleSupport (Parameter.image u (T.layer M k) i) := by
  obtain ⟨n,h⟩ := terminal_near M T (hf.compact (isCompact_singleton (x := p)))
  refine ⟨n,?_⟩
  intro k hk i he
  have hZ := layer_le M T k
  obtain ⟨x,hx,e⟩ := support_direct u.σ (hf.mono hZ) i he
  exact h k hk x ⟨hZ hx,e⟩ hx

variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A) (b : Atlas B) (hM : Coherent R M)

include a b hf hM in
theorem vanishes
    (h : ∀ k : ℕ, p ∉ moduleSupport (imageModule g q (T.graded (T.layer M k)))) :
    p ∉ moduleSupport (Parameter.image u M q) := by
  obtain ⟨n,hn⟩ := terminal_image u M p hf
  have step (k : ℕ) (hk : k ≤ n) :
      p ∉ moduleSupport (Parameter.image u (T.layer M k) q) := by
    induction hk using Nat.decreasingInduction with
    | self => exact hn n le_rfl q
    | of_succ k _ ih =>
      apply exact_layer u (T.layer M k) q ih
      have hZ := (graded_le (T.layer M k) T).trans (layer_le M T k)
      exact fun e => h k ((on_support u _ q b (T.graded_coherent (T.layer_coherent hM k))
        a (hf.mono hZ) p).mp e)
  exact step 0 (Nat.zero_le n)

end Oka.Grauert.Reduction
