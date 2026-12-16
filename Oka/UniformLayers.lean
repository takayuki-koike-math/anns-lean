module

public import Oka.UniformSections
public import Oka.NilpotentLayers

/-! Uniform vanishing passes up a locally nilpotent filtration. Neither a global nilpotence bound nor a section of the reduction map is required. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Uniformity
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf Cartan Cut StalkRing StalkModule LocalRank
variable {X : Type} [TopologicalSpace X] {A : Functions X}
variable {U V W L : Opens X} {I J : Type} [Fintype I] [Fintype J] {p : X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}
variable {T : Type}
variable (D : Thickening R A) (c : ℂ →+* Coeff R ⊤)
variable [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
variable (a : Atlas A)

def Stable (M : SheafOfModules.{0} R) (p : X) : Prop :=
  ∀ (U : Opens X), p ∈ U → ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧
    ∀ s : Sec M U, (∃ (W : Opens X) (j : W ≤ U), p ∈ W ∧ rst M j s = 0) → rst M i s = 0

include a

theorem through_part (hM : Coherent R M) (h : Stable (D.part M) p) : Stable M p := by
  intro U hp
  obtain ⟨V,i,hv,e⟩ := sections a (D.graded_coherent hM) hp
  obtain ⟨L,l,hl,k⟩ := h V hv
  refine ⟨L,l.trans i,hl,?_⟩
  rintro s ⟨W,j,hw,hs⟩
  have hz : D.member (rst M i s) := by
    apply D.reduce_zero
    rw [D.reduce_res]
    apply e (D.q M U s)
    rw [← ComplexStalk.at_res a.scalars j hw,← D.q_res,hs,map_zero,ComplexStalk.at_zero]
  let t : Sec (D.part M) V := ⟨rst M i s,hz⟩
  have ht : rst (D.part M) l t = 0 := by
    refine k t ⟨V ⊓ W,inf_le_left,⟨hv,hw⟩,?_⟩
    apply Subtype.ext
    change rst M (inf_le_left (b := W)) (rst M i s) = (0 : Sec M _)
    rw [rst_rst,← rst_rst M inf_le_right j,hs,rst_zero]
  rw [← rst_rst M l i]
  exact congrArg (action (D.inc M) L) ht |>.trans (map_zero _)

include D in
theorem stable (hM : Coherent R M) (p : X) : Stable M p := by
  obtain ⟨W,hw,n,hn⟩ := D.nil p
  have t : Stable (D.layer M n) p := by
    intro U hp
    refine ⟨W ⊓ U,inf_le_right,⟨hw,hp⟩,fun s _ => ?_⟩
    have h := D.kills_res hn (inf_le_left (b := U))
    rw [map_one] at h
    simpa only [one_smul] using D.annihilate h le_rfl (rst (D.layer M n) inf_le_right s)
  have step (k : ℕ) (_ : k < n) (ih : Stable (D.layer M (k+1)) p) :
      Stable (D.layer M k) p := through_part D a (D.layer_coherent hM k) ih
  exact Nat.decreasingInduction (motive := fun i _ => Stable (D.layer M i) p) step t (Nat.zero_le n)

include D in
theorem thick_sections (hM : Coherent R M) (hp : p ∈ U) :
    ∃ (V : Opens X) (i : V ≤ U), p ∈ V ∧
      ∀ s : Sec M U, ComplexStalk.germ c M hp s = 0 → rst M i s = 0 := by
  obtain ⟨V,i,hv,e⟩ := stable D a hM p U hp
  refine ⟨V,i,hv,fun s hs => e s ?_⟩
  obtain ⟨W,hw,j,h⟩ := ComplexStalk.vanishes hs
  exact ⟨W,j,hw,h⟩
end Oka.Grauert.Uniformity
