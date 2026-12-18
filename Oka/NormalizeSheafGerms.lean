module

public import Oka.NormalizeSheaf

/-! Germwise description of the structure sheaf and pullback along the projection. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}
variable {P Q : Opens (Branch A)}

theorem express (s : Coeff (functions A).R P) :
    Express A (fun x : P => (functions A).ev x s) :=
  (show sections A P from s).property

theorem hol_val (h : Weak A w.base f) :
    Hol (functions A) w (fun z => z.val f) := by
  obtain ⟨U,i,o,t⟩ := mem_nhds_iff.mp (near_weak h)
  let P : Opens (Branch A) := ⟨U,o⟩
  let s : sections A P :=
    ⟨fun x => x.val.val f,fun x => ⟨f,i x.property,Eventually.of_forall fun _ _ => rfl⟩⟩
  exact ⟨P,t,s,fun _ => rfl⟩

theorem hol_iff {b : Branch A → ℂ} :
    Hol (functions A) w b ↔ ∃ f, Weak A w.base f ∧ b =ᶠ[𝓝 w] (fun z => z.val f) := by
  constructor
  · rintro ⟨P,h,s,t⟩
    obtain ⟨f,hf,e⟩ := express s ⟨w,h⟩
    refine ⟨f,hf,?_⟩
    filter_upwards [e,P.isOpen.mem_nhds h] with z hz he
    exact (t ⟨z,he⟩).symm.trans (hz he)
  rintro ⟨f,hf,e⟩
  exact (hol_val hf).congr e.symm

theorem hol_base (h : Hol A w.base f) :
    Hol (functions A) w (f ∘ Branch.base) := by
  apply (hol_val h.weak).congr
  filter_upwards [((continuous_base _).tendsto w).eventually h.near] with z hz
  exact z.eval_hol hz
end Oka.Grauert.Normalize
