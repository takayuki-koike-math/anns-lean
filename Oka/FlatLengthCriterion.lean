module

public import Oka.AnalyticJetLength

/-! Flatness and local freeness detected by maximal lengths at a cofinal set of infinitesimal orders. -/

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

theorem length_eq {r : ℕ} (h : FreeNear M p r) (n : ℕ) :
    lengthAt D c M p n = r * ringLength D c p n := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := scalarTower D c p
  let _ := structureAt c M p
  let _ := tower c M p
  obtain ⟨U,hp,I,fI,e,⟨t⟩⟩ := h
  have h := frame_basis c M p (frame_of_iso t) hp
  rw [← e]
  exact JetLength.of_injective (maximal D p) _ h.surjective
    (ring_finite D c p b hc) h.injective n

theorem shorter (hM : Coherent S M) (hn : ¬FreeNear M p (size D c M p)) :
    ∃ k : ℕ, ∀ n ≥ k, lengthAt D c M p n < size D c M p * ringLength D c p n := by
  let _ := StalkRing.ring D p
  let _ := Module.compHom (stalk S p) (StalkModule.constants c p)
  let _ := scalarTower D c p
  let _ := structureAt c M p
  let _ := tower c M p
  have := StalkRing.noetherian D b p
  let _ := StalkRing.isLocal D b p
  obtain ⟨U,hp,v,hv⟩ := minimal D c M p b hc hM.1
  have h := (onto_iff c M p _).mpr (germs_generate c hv hp)
  have he : ¬ Function.Injective (synthesized c M p (germs c v hp)) := by
    intro e
    have hk := near_of_basis c M p _ hM ⟨e,h⟩
    rw [Fintype.card_fin] at hk
    exact hn hk
  have e := JetLength.strict (maximal D p) (germs c v hp) h
    (ring_finite D c p b hc) (maximal_ne_top p D b) he
  rw [Fintype.card_fin] at e
  exact e

theorem free_iff_length (hM : Coherent S M) :
    FreeNear M p (size D c M p) ↔ ∀ k : ℕ, ∃ n ≥ k,
      lengthAt D c M p n = size D c M p * ringLength D c p n := by
  refine ⟨fun h k => ⟨k,le_rfl,length_eq D c M p b hc h k⟩,fun h => ?_⟩
  by_contra hn
  obtain ⟨k,hk⟩ := shorter D c M p b hc hM hn
  obtain ⟨n,hn,e⟩ := h k
  exact (hk n hn).ne e

theorem flat_size (hM : Coherent S M) :
    FlatAt D c M p ↔ FreeNear M p (size D c M p) := by
  rw [flat_iff D c M p b hM]
  refine ⟨?_,fun h => ⟨_,h⟩⟩
  rintro ⟨r,h⟩
  rwa [size_of_near D c M p b hc h]

theorem flat_iff_length (hM : Coherent S M) :
    FlatAt D c M p ↔ ∀ n, lengthAt D c M p n = size D c M p * ringLength D c p n := by
  rw [flat_size D c M p b hc hM]
  exact ⟨length_eq D c M p b hc,fun h =>
    (free_iff_length D c M p b hc hM).mpr fun k => ⟨k,le_rfl,h k⟩⟩

end Oka.Grauert.LocalRank
