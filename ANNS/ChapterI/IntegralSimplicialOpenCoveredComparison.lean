module

public import ANNS.ChapterI.IntegralSimplicialOpenLocalComparison

/-! # Local-to-global comparison F for simplicial sets supported by an open family

The open family need not cover the ambient topological space. It suffices
that every simplex of each of the two actual complexes lies in one member.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
open Set Function CategoryTheory TopologicalSpace
open scoped Simplicial

namespace ANNS.Integral.SimplicialOpen
open ANNS.Integral.SimplicialCochains NativeCechForms

universe u v w
variable (F : Type w) [AddCommGroup F]
variable {M : Type u} [TopologicalSpace M] {X Y : SSet.{u}}
    (z : X ⟶ SmallSingular.singular M) {κ : Type v} (U : κ → Opens M)

def Covered : Prop := ∀ a (s : X.obj a),∃ i,s ∈ (localized z (U i)).obj a

theorem smallOn_of_covered (h : Covered z U) : SmallOn z U := fun a s _ ↦ h a s

theorem localized_ambient_eq_top (h : Covered z U) : localized z (ambient U)=⊤ := by
  apply le_antisymm le_top
  intro a s _
  obtain ⟨i,hi⟩ := h a s
  exact localized_mono z (le_iSup U i) a hi

def wholeIsoOn (W : Opens M) (h : localized z W=⊤) : (localized z W : SSet) ≅ X :=
  SSet.Subcomplex.eqToIso h ≪≫ SSet.Subcomplex.topIso X

variable (zX : X ⟶ SmallSingular.singular M) (zY : Y ⟶ SmallSingular.singular M)
    (f : X ⟶ Y) (hf : zX=f ≫ zY)

theorem covered_comparison_bijective (hX : Covered zX U) (hY : Covered zY U)
    (hloc : ∀ p (t : Fin (p+1) → κ) q,
      Bijective (cohomologyPullback F (localizedMap zX zY f hf (intersection U t)) q)) (q : ℕ) :
    Bijective (cohomologyPullback F f q) := by
  have h := localized_comparison_bijective F zX zY f hf U
    (smallOn_of_covered zX U hX) (smallOn_of_covered zY U hY) hloc q
  apply cohomologyPullback_bijective_of_square F
    (wholeIsoOn zX (ambient U) (localized_ambient_eq_top zX U hX)).symm
    (wholeIsoOn zY (ambient U) (localized_ambient_eq_top zY U hY)).symm f
    (localizedMap zX zY f hf (ambient U)) _ q h
  ext a : 1
  apply ConcreteCategory.hom_ext
  intro s
  rfl

end ANNS.Integral.SimplicialOpen
