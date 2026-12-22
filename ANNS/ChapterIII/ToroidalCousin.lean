module

public import ANNS.ChapterIII.ToroidalStein

/-! # ANNS III.2.202. Additive Cousin splitting for arbitrary covers of the punctured product -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5800
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open Set Filter Function Metric ANNS Topology
open scoped Topology Classical Real
namespace ANNS.ChapterIII.Kazama.Toroidal

open Suspension
open Pluriharmonic.Punctured (τ τ_ne_zero branch branch_analytic branch_exp)

variable {a : ℂ} {θ : ℝ} {x y : E} {f g : E → ℂ}

open Oka.AnalyticSheaf
open ANNS.ChapterII OrderedCech OrderedCech.Comparison FiberExpansion
attribute [local instance] OrderedCech.has_ext
variable {U : Opens E} {I : Type} {V : I → Opens U}

theorem one_split (h : Oka.Stein.HolomorphicallyConvex E U)
    (hv : iSup V = ⊤) (z : A (holo U) V 1) (hz : d (holo U) V 1 z = 0) :
    ∃ t, d (holo U) V 0 t = z := by
  apply (cl_zero_iff z hz).mp
  apply degree_one_inj (holo U) hv
  exact (vanish h (q:=1) one_pos).elim _ _

def values (t : A (holo U) V 0) (i : I) : E → ℂ :=
  functionOfSection U (V i) (point (holo U).obj V t i le_rfl)

theorem split (h : Oka.Stein.HolomorphicallyConvex E U)
    (hv : iSup V = ⊤) (c : I → I → E → ℂ)
    (ha : ∀ i j (x : U), x ∈ V i → x ∈ V j → AnalyticAt ℂ (c i j) x.val)
    (hd : ∀ i j k (x : U), x ∈ V i → x ∈ V j → x ∈ V k →
      c j k x.val - c i k x.val + c i j x.val = 0) :
    ∃ b : I → E → ℂ, (∀ i (x : U),x ∈ V i → AnalyticAt ℂ (b i) x.val) ∧
      ∀ i j (x : U), x ∈ V i → x ∈ V j → b j x.val - b i x.val = c i j x.val := by
  have ht (i j : I) : AnalyticOnNhd ℂ (c i j) (ambientOpen U (V i ⊓ V j)) := by
    rintro _ ⟨x,hx,rfl⟩
    exact ha i j x hx.1 hx.2
  let w (i j : I) : S (holo U).obj (V i ⊓ V j) :=
    sectionOfAnalytic U _ (c i j) (ht i j)
  let z := CechOne.pairs (holo U) V w
  have hz : d (holo U) V 1 z = 0 := by
    apply (CechOne.closed_iff _).mpr
    intro i j k W hi hj hk
    unfold z
    rw [CechOne.pairs_apply,CechOne.pairs_apply,CechOne.pairs_apply]
    apply section_ext_value (D:=U) (E:=E) (U:=W)
    exact fun x => hd i j k x.val (hi x.property) (hj x.property) (hk x.property)
  obtain ⟨b,hb⟩ := one_split h hv z hz
  refine ⟨values b,fun i x hx => functionOfSection_analytic U (V i) _ _ ⟨x,hx,rfl⟩,?_⟩
  intro i j x hi hj
  let T := V i ⊓ V j
  have e := congrArg (fun z => edge (holo U).obj V z i j (show T ≤ V i from inf_le_left)
    inf_le_right) hb
  dsimp only [d,z] at e
  rw [delta_zero,CechOne.pairs_apply] at e
  let y : T := ⟨x,hi,hj⟩
  have he := congrArg (sectionValue (D:=U) (E:=E) (U:=T) y) e
  unfold values
  exact (congrArg₂ (· - ·)
    (functionOfSection_value U (V j) _ ⟨x,hj⟩)
    (functionOfSection_value U (V i) _ ⟨x,hi⟩)).trans he

end ANNS.ChapterIII.Kazama.Toroidal
