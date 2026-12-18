module

public import Oka.NormalizeUniversal

/-! Descent of germs over regular points along an arbitrary normalization. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan Second FiniteMap
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}
variable {G : I → X → ℂ} {r s : Y → ℂ}
variable {j : TopCat.of Y ⟶ TopCat.of X} {q : Y}
variable {u : Grauert.Map B A j} (h : IsNormalization u)

theorem chart_pull {k : TopCat.of Y ⟶ TopCat.of X} (e : Chart B A k)
    (hf : Hol A (k q) f) : Hol B q (f ∘ k) := by
  obtain ⟨U,hu,s,t⟩ := hf
  obtain ⟨a,ha⟩ := e.pull (U := pre k U) (V := U) (fun _ h => h) s
  exact ⟨_,hu,a,fun y => (ha y y.property).trans (t _)⟩

/-- A set-theoretic section; it is only used on the regular part of the base. -/
def IsNormalization.choose (x : X) : Y := (h.onto x).choose

theorem IsNormalization.choose_proj (x : X) : j (h.choose x) = x := (h.onto x).choose_spec

theorem IsNormalization.choose_reg {y : Y} (hy : j y ∈ reg A) :
    h.choose (j y) = y :=
  (h.injective (h.choose_proj _).symm hy).symm

theorem IsNormalization.equiv_choose (x : regularOpen A) :
    (h.equiv.symm x).val = h.choose x.val := by
  have e : j (h.equiv.symm x).val = x.val :=
    congrArg Subtype.val (h.equiv.apply_symm_apply x)
  exact h.injective (e.trans (h.choose_proj x.val).symm) (by rw [e]; exact x.property)

theorem IsNormalization.choose_hol (e : p ∈ reg A) (k : Hol B (h.choose p) r) :
    Hol A p (r ∘ h.choose) := by
  let x : regularOpen A := ⟨p,e⟩
  have t : Hol B (h.equiv.symm x).val r := by
    rw [h.equiv_choose]
    exact k
  apply (hol_onOpen (x := x)).mp
  have b : Hol (onOpen B (pre j (regularOpen A))) (h.equiv.symm x) (r ∘ Subtype.val) :=
    hol_onOpen.mpr t
  apply (chart_pull (k := SteinFactor.hom h.equiv.symm)
    (SteinFactor.chart_inverse h.chart) b).congr
  exact Eventually.of_forall fun y => congrArg r (h.equiv_choose y)
end Oka.Grauert.Normalize
