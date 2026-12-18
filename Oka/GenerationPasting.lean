module

public import Oka.GenerationByFibre

/-! Pasting lifts on a finite family of fibres over pairwise disjoint neighbourhoods. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Generation
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan FibrePairs Thickening
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {f : TopCat.of X ⟶ TopCat.of Y}
variable (σ : S ⟶ ((Opens.map f).sheafPushforwardContinuous RingCat
  (Opens.grothendieckTopology Y) (Opens.grothendieckTopology X)).obj R)
variable {M N : SheafOfModules.{0} R}
variable {x y : X} {Z K L : Set X} {E : Set Y} {V W : Opens Y} {U P Q : Opens X}
variable {I : Type}

variable (e : M ⟶ N) (s : Sec N ⊤)

theorem finite_paste [T2Space Y] {F : Set Y} (d : F.Finite) (k : K ⊆ f ⁻¹' F) :
    Near e s K ↔ ∀ p, Near e s (K ∩ Fiber f p) := by
  constructor
  · exact fun h p => near_mono e h inter_subset_left
  · intro h
    obtain ⟨W,hW,he⟩ := d.t2_separation
    choose U hu t ht using fun p : F => h p.val
    let B (p : F) : Opens X := U p ⊓ pre f ⟨W p,(hW p).2⟩
    let V := ⨆ p, B p
    have i (p : F) : B p ≤ V := le_iSup B p
    have j (p : F) : B p ≤ U p := inf_le_left
    have cov : ∀ x ∈ V, ∃ p : F, x ∈ B p := fun _ hx => Opens.mem_iSup.mp hx
    have sep (p q : F) (x : X) (a : x ∈ B p) (b : x ∈ B q) : p = q :=
      Subtype.ext (he.elim_set p.property q.property (f x) a.2 b.2)
    obtain ⟨v,hv⟩ := Transfer.glue M i cov sep (fun p => rst M (j p) (t p))
    refine ⟨V,fun x hx => Opens.mem_iSup.mpr ⟨⟨f x,k hx⟩,hu _ ⟨hx,rfl⟩,(hW _).1⟩,v,
      local_eq N i cov _ _ ?_⟩
    intro p
    rw [← action_res,hv,action_res,ht,rst_rst,rst_rst]
end Oka.Grauert.Generation
