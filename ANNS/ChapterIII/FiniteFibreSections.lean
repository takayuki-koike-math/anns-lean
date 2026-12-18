module

public import ANNS.ChapterIII.FiniteHolomorphicMap
public import ANNS.ChapterIII.SpaceDimension
public import Oka.FibreStalkPieces

/-! # ANNS III.2.54. Extending any single germ to a section above a target neighbourhood -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical
open Coherence ANNS.ChapterII.SheafModules

variable {R T : LocRingSpC} {x : R.space} {U V W : Opens R.space} {n m k : ℕ}

namespace AnalyticGeometry

open QuotientCoherence (germAt germAt_res)

variable {A B : Set R.space} {D : Opens (H n)}

open LocalCoordinates

namespace FiniteDimension

open Dimension
open Atlas.Ramification (FiniteMap)
open Oka.Transfer (pre pre_le Fiber FiniteOver)
open scoped ENat

variable (f : R ⟶ T) {Y : Opens T.space} {y : T.space}

abbrev base (f : R ⟶ T) : TopCat.of R.space ⟶ TopCat.of T.space := f.val.base

theorem finite_over (hf : FiniteMap f) : FiniteOver (base f) where
  finite := hf.2
  closed y D h := by
    let E := base f '' ((D : Set R.space)ᶜ)
    have he : IsClosed E := hf.1.isClosedMap _ D.isOpen.isClosed_compl
    refine ⟨⟨Eᶜ,he.isOpen_compl⟩,?_,?_⟩
    · rintro ⟨x,hx,hxy⟩
      exact hx (h ⟨x,hxy⟩)
    intro x hx
    exact by_contra fun hn ↦ hx ⟨x,hn,rfl⟩

theorem prescribe [T2Space R.space] (h : FiniteOver (base f))
    (hy : y ∈ Y) (a : ∀ x : Fiber (base f) y, LocalRing R x.val) :
    ∃ V : Opens T.space, V ≤ Y ∧ y ∈ V ∧ ∃ t : Sections R.space (pre (base f) V),
      ∀ x : Fiber (base f) y, ∀ hx : x.val ∈ pre (base f) V,
        germAt R hx t = a x := by
  choose D hd s hs using fun x ↦ R.space.presheaf.exists_germ_eq (a x)
  obtain ⟨V,i,hv,P,k,j,hp,hc,hsep⟩ := Oka.Grauert.FibreStalk.pieces h hy D hd
  let M := SheafOfModules.unit (structureSheaf R)
  obtain ⟨t,ht⟩ := Oka.Transfer.glue M j hc hsep fun x ↦
    R.space.presheaf.map (homOfLE (k x)).op (s x)
  refine ⟨V,i,hv,t,fun x hx ↦ ?_⟩
  have e : R.space.presheaf.map (homOfLE (j x)).op t =
      R.space.presheaf.map (homOfLE (k x)).op (s x) := ht x
  exact (germAt_res (j x) (hp x) t).symm.trans
    ((congrArg (germAt R (hp x)) e).trans
      ((germAt_res (k x) (hp x) _).trans (hs x)))

theorem lift_germ [T2Space R.space] (h : FiniteOver (base f))
    (hy : f.val.base x ∈ Y) (a : LocalRing R x) :
    ∃ (V : Opens T.space) (_ : V ≤ Y) (hV : f.val.base x ∈ V)
      (t : Sections R.space (pre (base f) V)), germAt R (U := pre (base f) V)
        (x := x) hV t = a := by
  let g := Function.update (fun z ↦ (0 : LocalRing R z)) x a
  obtain ⟨V,i,hv,t,ht⟩ := prescribe f h hy (fun z ↦ g z.val)
  exact ⟨V,i,hv,t,(ht ⟨x,rfl⟩ hv).trans (Function.update_self _ _ _)⟩

end FiniteDimension

end AnalyticGeometry

end ANNS.ChapterIII.ComplexGeometry
