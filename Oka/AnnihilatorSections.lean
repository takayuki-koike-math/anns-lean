module

public import Oka.SystemRelations

/-! Finite scalar solutions for the common annihilator of a finite family of local sections. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.StalkAnnihilator
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer AnalyticSheaf
variable {Y : Type} [TopologicalSpace Y] {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y} {p : Y} {I J : Type} [Fintype I] [Fintype J]
variable {M N : SheafOfModules.{0} S}

def Kills (s : I → Sec M U) (i : V ≤ U) (a : Coeff S V) : Prop :=
  ∀ t : I, a • rst M i (s t) = 0

omit [Fintype I] in
theorem Kills.restrict {i : V ≤ U} {s : I → Sec M U} {a : Coeff S V}
    (h : Kills s i a) (j : W ≤ V) : Kills s (j.trans i) (ρ S j a) := by
  intro t
  simpa only [rst_smul,rst_rst,rst_zero] using congrArg (rst M j) (h t)

theorem solve (hm : Coherent S M) (s : I → Sec M U) (hp : p ∈ U) :
    ∃ (V : Opens Y) (i : V ≤ U) (_ : p ∈ V) (J : Type) (_ : Fintype J)
      (g : J → Coeff S V), (∀ j, Kills s i (g j)) ∧
        ∀ (W : Opens Y) (k : W ≤ V) (a : Coeff S W), Kills s (k.trans i) a →
          ∀ y ∈ W, ∃ (T : Opens Y) (r : T ≤ W), y ∈ T ∧
            ∃ b : J → Coeff S T, (∑ j, b j * ρ S (r.trans k) (g j)) = ρ S r a := by
  obtain ⟨V,i,hv,J,fj,G,hG,e⟩ := solved_all M hm (fun t (_ : Unit) => s t) p hp
  refine ⟨V,i,hv,J,fj,fun j => G j (),?_,?_⟩
  · intro j t
    simpa only [Equation,Fintype.sum_unique] using hG j t
  intro W k a ha y hy
  obtain ⟨T,r,ht,b,hb⟩ := e W k (fun _ => a)
    (fun t => by simpa only [Equation,Fintype.sum_unique] using ha t) y hy
  exact ⟨T,r,ht,b,hb ()⟩
end Oka.Grauert.StalkAnnihilator
