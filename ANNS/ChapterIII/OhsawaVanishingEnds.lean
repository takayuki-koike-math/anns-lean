module

public import ANNS.ChapterIII.OhsawaInfinityDegreeZero
public import ANNS.ChapterIII.OhsawaOpenEnds
public import ANNS.ChapterIII.KazamaChangeOfRepresentatives
public import ANNS.ChapterIII.DolbeaultCohomology

/-! # ANNS III.2.192. Compact Dolbeault vanishing implies extension of holomorphic germs at infinity. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2540000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 6000
open ANNS ANNS.ChapterII ANNS.ChapterII.LocalDeRham
open ComplexGeometry HolBundle Presentation Dolbeault ComplexTangent
open ScalarForms ScalarForms.Smooth ANNS.ChapterIII.Bidegree Bidegree.WithFrame
open Kazama.Potentials
open Set Function Filter
open scoped ContDiff Manifold Topology TensorProduct Bundle
open SheafModules.CompactSequence (outside reverse)
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {n : ℕ} {Ω : Opens X}
variable [T2Space X] [SigmaCompactSpace X] (b : A.Pure n)

theorem vanishing_ends (h : Subsingleton (Dolc (line A) b 0 1)) : AtInfinity A ⊤ := by
  let _ := b.charted
  let _ := b.real ∞
  let D := diagramA (line A) b 0
  intro K k _ f hf
  let C : Compacts (TopCat.of X) := ⟨K,k⟩
  let W : Opens X := outside C
  let s := A.ofGood W f (fun z hz => hf z ⟨trivial,hz⟩)
  obtain ⟨v,hv,dv⟩ := closed_of_hol s
  have u : Represents v f := hv.congr (by
    intro x hx
    exact Atlas.extend_eq s ⟨x,hx⟩)
  let z : D.OpenCycles (outside C) 0 := ⟨v,dv⟩
  obtain ⟨L,i,t,e⟩ := lift_zero D (resolutionA (line A) b 0) h C z
  let w : Sections A ⊤ 0 0 := t.val
  obtain ⟨g,hg⟩ := hol_of_closed (v:=w) t.property
  have a := u.cut (reverse i)
  have q := hg.cut (le_top : outside L ≤ ⊤)
  change Kazama.Potentials.cut (le_top : outside L ≤ ⊤) w =
    Kazama.Potentials.cut (reverse i) v at e
  rw [e] at q
  exact ⟨Atlas.extend g,fun _ hx => Atlas.extend_good g hx,L,L.isCompact,
    fun _ _ => trivial,fun _ hx => a.eqOn q hx.2⟩

omit [SigmaCompactSpace X] in
theorem from_vanishing {b : A.Pure n} [SigmaCompactSpace ↥Ω]
    (h : Subsingleton (Dolc (line (A.openAtlas Ω)) (Atlas.open_pure b Ω) 0 1))
    (t : _root_.IsPreconnected (Ω : Set X)) (l : IsCompact (closure (Ω : Set X)))
    (w : (frontier (Ω : Set X)).Nonempty) :
    (∀ K : Set X, ∀ k : IsCompact K, K ⊆ Ω → NoCompactComponent Ω K → Extension A Ω k) ∧
      _root_.IsConnected (frontier (Ω : Set X)) :=
  consequences (vanishing_ends _ h) t l w

end ANNS.ChapterIII.Ohsawa.Hartogs
