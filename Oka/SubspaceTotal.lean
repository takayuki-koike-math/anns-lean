module

public import Oka.RestrictionRightExact
public import Oka.GrauertWindow

/-! Linear combinations of sections and the local image criterion for a presentation. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Restriction
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan StalkRing StalkModule AnalyticSets LocalRank Components Stein.Thickening
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable (D : Thickening S B) (c : ℂ →+* Coeff S ⊤)
variable {M N : SheafOfModules.{0} S} {E : Set Y}
variable {U V W : Opens Y} {P Q L : Opens E} {p : E} {I : Type}
variable {J : Type} [Fintype I] [Fintype J] {s : I → Sec M U} {i : V ≤ U} {t : J → Row S I V}

def total (s : I → Sec M U) (i : V ≤ U) (a : Row S I V) : Sec M V :=
  ∑ j, a j • rst M i (s j)

theorem total_res (a : Row S I V) (j : W ≤ V) :
    rst M j (total s i a) = total s (j.trans i) (Grauert.cut j a) := by
  simp only [total,rst_sum,rst_smul,rst_rst,Grauert.cut]

theorem total_mix (j : W ≤ V) (b : Row S J W) :
    total s (j.trans i) (mix t j b) =
      ∑ l, b l • rst M j (total s i (t l)) := by
  simp only [total,mix,rst_sum,rst_smul,rst_rst,Finset.sum_smul,mul_smul,Finset.smul_sum]
  rw [Finset.sum_comm]

theorem mixed_zero (h : Relators s i t) (j : W ≤ V) (b : Row S J W) :
    total s (j.trans i) (mix t j b) = 0 := by
  rw [total_mix (i := i)]
  apply Finset.sum_eq_zero
  intro l _
  rw [show total s i (t l) = 0 from h.1 l,rst_zero,smul_zero]

theorem presentation_exact (h : Relators s i t) (j : W ≤ V) (a : Row S I W) :
    total s (j.trans i) a = 0 ↔
      ∀ x ∈ W, ∃ (T : Opens Y) (k : T ≤ W), x ∈ T ∧
        ∃ b, Grauert.cut k a = mix t (k.trans j) b := by
  refine ⟨fun e x hx => ?_,fun e => ?_⟩
  · obtain ⟨T,k,z,b,u⟩ := h.2 W j a e x hx
    exact ⟨T,k,z,b,(funext u).symm⟩
  · choose L k hl b hb using fun x : W => e x.val x.property
    apply local_eq M k (fun x hx => ⟨⟨x,hx⟩,hl _⟩)
    intro x
    rw [total_res,hb,rst_zero]
    exact mixed_zero h ((k x).trans j) (b x)
end Oka.Grauert.Restriction

