module

public import Oka.MinimalFrames

/-! Constancy of the residue dimension detects local freeness on any reduced analytic base. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.LocalRank
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Stein Transfer AnalyticSheaf ComplexStalk StalkRing
variable {Y : Type} [TopologicalSpace Y] {B : Functions Y}
variable {S : TopCat.Sheaf RingCat.{0} (TopCat.of Y)}
variable {U V W : Opens Y}
variable (D : Thickening S B)
variable {c : ℂ →+* Coeff S ⊤} {M N : SheafOfModules.{0} S} {p : Y}
open StalkModule Stein.Thickening
variable (c) (M) (p)
variable {I J : Type} [Fintype I] [Fintype J]
variable (b : Atlas B) (hc : (D.map ⊤).comp c = b.scalars)


include hc

theorem minimal_relation {s : I → Sec M U} (hs : Generates M s)
    (e : size D c M p = Fintype.card I) (i : V ≤ U) (hp : p ∈ V)
    (a : Row S I V) (ha : Equation M s i a) (k : I) :
    B.ev ⟨p,hp⟩ (D.map V (a k)) = 0 := by
  let z := StalkRing.germ S hp ∘ a
  have h := project_combination D c M p b hc (germs c s (i hp)) z
  have he : combine c s (i hp) z = 0 := by
    rw [show z = StalkRing.germ S hp ∘ a from rfl,combine_germs,show
      (∑ j, a j • rst M i (s j)) = 0 from ha,at_zero]
  have hz : StalkRing.eval D p ∘ z = 0 :=
    columns_injective D c M p b hc _ (germs_generate c hs (i hp)) e
      (h.symm.trans (((congrArg (project D c M p) he).trans (map_zero _)).trans
        (map_zero _).symm))
  exact (eval_germ D hp (a k)).symm.trans (congrFun hz k)

theorem frame_constant (hD : ∀ V, Function.Injective (D.map V))
    {s : I → Sec M U} (hs : Generates M s) (e : ∀ y ∈ U, size D c M y = Fintype.card I) :
    Frame s := by
  refine ⟨hs,?_⟩
  intro V i a ha
  funext k
  apply hD V
  apply B.ext
  intro y
  rw [Pi.zero_apply,map_zero,map_zero]
  exact minimal_relation D c M y.val b hc hs (e y.val (i y.property)) i y.property a ha k

theorem constant_iff (hD : ∀ V, Function.Injective (D.map V)) (hM : M.IsFiniteType)
    (r : ℕ) : (∀ᶠ y in 𝓝 p, size D c M y = r) ↔ FreeNear M p r := by
  refine ⟨fun h => ?_,constant_of_near D c M p b hc⟩
  have e := h.self_of_nhds
  obtain ⟨V,hv,s,hs⟩ := minimal D c M p b hc hM
  obtain ⟨W,hw,ho,hp⟩ := mem_nhds_iff.mp h
  let U := (⟨W,ho⟩ : Opens Y) ⊓ V
  let i : U ≤ V := inf_le_right
  have hr := (Fintype.card_fin (size D c M p)).trans e
  exact ⟨U,⟨hp,hv⟩,Fin (size D c M p),inferInstance,hr,
    ⟨trivialization _ (frame_constant D c M b hc hD (hs.cut i)
      (fun _ hy => (hw hy.1).trans hr.symm))⟩⟩

omit hc in
theorem reduced (N : SheafOfModules.{0} B.R) (hN : N.IsFiniteType) (r : ℕ) :
    (∀ᶠ y in 𝓝 p, size B.trivialThickening b.scalars N y = r) ↔ FreeNear N p r :=
  constant_iff B.trivialThickening b.scalars N p b rfl (fun _ => Function.injective_id) hN r

end Oka.Grauert.LocalRank
