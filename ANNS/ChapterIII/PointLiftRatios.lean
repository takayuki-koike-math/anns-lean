module

public import ANNS.ChapterIII.PointLiftPrincipal

/-! # ANNS III.2.71–72. Holomorphic quotients of the coordinates on the test space -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 246000

namespace ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open ANNS.ChapterII ANNS.ChapterII.Ringed LocRingSpC Filter Set
open scoped Topology Classical
set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7400
variable {R T S L : LocRingSpC} {n m : ℕ}
open Modification IdentityGluing Cartier Cartier.Pullback LocalEquation
open PointBlowup ANNS.ChapterIII.ComplexTangent
open QuotientCoherence (germAt germAt_res)
open LocalCoordinates IsLocalRing
open scoped nonZeroDivisors
attribute [local instance] OpenLift.incl_open
variable {Ω : Opens (H m)} {D : Opens (H (n+1))} {p : D}
    {x : R.space} {y : T.space} {U V : Opens R.space}

theorem restrict_divides (u : T ⟶ R) (hu : ∀ z, u.val.base z ∈ U)
    {s t : Sections R.space ⊤} (he : cut (show U ≤ ⊤ from le_top) s ∣ cut le_top t) :
    pull u s ∣ pull u t := by
  let w := Pullback.read u (show ⊤ ≤ pre u U from fun z _ => hu z)
  have h (b : Sections R.space ⊤) : w (cut le_top b) = pull u b := by
    apply TopCat.Presheaf.section_ext T.space.sheaf
    intro z _
    change germAt T (x := z) (U := ⊤) trivial (Pullback.read u _ (cut le_top b)) =
      globalGerm T z (pull u b)
    rw [germ_read,LocalEquation.germ_cut]
    exact local_global u z b
  rw [← h s,← h t]
  exact map_dvd w he

theorem divide_simultaneous {ι : Type} [Finite ι] (s : Sections R.space ⊤)
    (t : ι → Sections R.space ⊤)
    (hd : ∀ j, globalGerm R x s ∣ globalGerm R x (t j)) :
    ∃ U : Opens R.space, x ∈ U ∧ ∃ b : ι → Sections (R.restrict U).space ⊤,
      ∀ j, pull (inclusion R U) (t j) = pull (inclusion R U) s * b j := by
  have h (j : ι) : ∃ U : Opens R.space, x ∈ U ∧
      cut (show U ≤ ⊤ from le_top) s ∣ cut le_top (t j) := by
    obtain ⟨U,i,k,hu,he⟩ := local_division (x := x) (f := s) (g := t j) trivial trivial (hd j)
    exact ⟨U,hu,he⟩
  choose V hv he using h
  obtain ⟨W,hl,ho,hx⟩ := mem_nhds_iff.mp
    (eventually_all.mpr (fun j => (V j).isOpen.eventually_mem (hv j)))
  let U : Opens R.space := ⟨W,ho⟩
  have t' (j : ι) := restrict_divides (U := V j) (inclusion R U)
    (fun z => hl z.property j) (he j)
  choose b hb using t'
  exact ⟨U,hx,b,hb⟩

theorem ratios (f : R ⟶ model D) (hx : f.val.base x = p)
    (hi : Modules.Invertible (extendIdeal f (vanishing (model D) {p})).asModule) :
    ∃ (U : Opens R.space) (_ : x ∈ U) (i : Fin (n+1))
      (b : Fin n → Sections (R.restrict U).space ⊤), ∀ j,
      pull (inclusion R U ≫ f) (offset p (i.succAbove j)) =
        pull (inclusion R U ≫ f) (offset p i) * b j := by
  obtain ⟨i,hd⟩ := generating f p hx hi
  obtain ⟨U,hu,b,hb⟩ := divide_simultaneous _ (fun j => pull f (offset p (i.succAbove j)))
    (fun j => hd (i.succAbove j))
  exact ⟨U,hu,i,b,hb⟩

end ANNS.ChapterIII.ComplexGeometry.AnalyticGeometry.Resolution.StrictBlowup.Coordinates
