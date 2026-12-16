module

public import Oka.ReductionAction

/-! Local spans in a module over a sheaf of possibly nonreduced rings. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Stein.Thickening
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
open AnalyticSheaf Transfer Cartan
variable {X : Type} [TopologicalSpace X]
variable {U W T : Opens X} {I J L : Type} {p : X}
variable {A : Functions X}
variable {R : TopCat.Sheaf RingCat.{0} (TopCat.of X)}
variable {M N : SheafOfModules.{0} R}


def spanAt (M : SheafOfModules.{0} R) (g : I → Sec M U) (i : W ≤ U) :=
  Submodule.span (Coeff R W) (range fun j => rst M i (g j))

theorem span_cut {g : I → Sec M U} {i : W ≤ U} {s : Sec M W}
    (h : s ∈ spanAt M g i) (k : T ≤ W) : rst M k s ∈ spanAt M g (k.trans i) := by
  induction h using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨j,rfl⟩ := ha
    rw [rst_rst]
    exact Submodule.subset_span ⟨j,rfl⟩
  | zero => rw [rst_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h h' => rw [rst_add]; exact Submodule.add_mem _ h h'
  | smul _ _ _ h => rw [rst_smul]; exact Submodule.smul_mem _ _ h

def nearSpan (M : SheafOfModules.{0} R) (g : I → Sec M U)
    (i : W ≤ U) (p : X) (hp : p ∈ W) : Submodule (Coeff R W) (Sec M W) where
  carrier := {s | ∃ (T : Opens X) (k : T ≤ W), p ∈ T ∧ rst M k s ∈ spanAt M g (k.trans i)}
  zero_mem' := ⟨_,le_rfl,hp,by rw [rst_zero]; exact Submodule.zero_mem _⟩
  add_mem' := by
    rintro s t ⟨Y,j,hy,h⟩ ⟨Z,k,hz,h'⟩
    refine ⟨Y ⊓ Z,inf_le_left.trans j,⟨hy,hz⟩,?_⟩
    rw [rst_add]
    exact Submodule.add_mem _ (by simpa only [rst_rst] using span_cut h (inf_le_left (b := Z)))
      (by simpa only [rst_rst] using span_cut h' (inf_le_right (a := Y)))
  smul_mem' := by
    rintro a t ⟨Y,j,hy,h⟩
    exact ⟨Y,j,hy,by rw [rst_smul]; exact Submodule.smul_mem _ _ h⟩

def Generates (M : SheafOfModules.{0} R) (g : I → Sec M U) : Prop :=
  ∀ {W : Opens X} (i : W ≤ U) (s : Sec M W) (p : X) (hp : p ∈ W), s ∈ nearSpan M g i p hp

theorem Generates.cut {g : I → Sec M U} (h : Generates M g) (i : W ≤ U) :
    Generates M (fun j => rst M i (g j)) := by
  intro Y j s p hp
  obtain ⟨Z,k,hz,hh⟩ := h (j.trans i) s p hp
  refine ⟨Z,k,hz,?_⟩
  simpa only [spanAt,rst_rst] using hh

theorem Generates.expand [Fintype I] {g : I → Sec M U} (h : Generates M g) (i : W ≤ U)
    (s : Sec M W) (p : X) (hp : p ∈ W) :
    ∃ (T : Opens X) (k : T ≤ W), p ∈ T ∧ ∃ a : I → Coeff R T,
      (∑ j, a j • rst M (k.trans i) (g j)) = rst M k s := by
  obtain ⟨T,k,ht,hh⟩ := h i s p hp
  exact ⟨T,k,ht,(Submodule.mem_span_range_iff_exists_fun _).mp hh⟩

theorem generating (h : M.IsFiniteType) (p : X) :
    ∃ (U : Opens X), p ∈ U ∧ ∃ (I : Type) (_ : Fintype I) (g : I → Sec M U),
      Generates M g := by
  obtain ⟨V,hv,I,fi,g,hg⟩ := SiteSections.getSections M h p
  refine ⟨V,hv,I,fi,g,?_⟩
  intro W i s x hx
  obtain ⟨T,k,l,ht,b,hb⟩ := hg W i s x hx
  exact ⟨T,k,ht,(Submodule.mem_span_range_iff_exists_fun _).mpr ⟨b,hb⟩⟩

theorem finite_of (h : ∀ p : X, ∃ (U : Opens X), p ∈ U ∧
    ∃ (I : Type) (_ : Fintype I) (g : I → Sec M U), Generates M g) : M.IsFiniteType := by
  apply SiteSections.isFiniteType_of_generators
  intro p
  obtain ⟨V,hp,I,fi,g,hg⟩ := h p
  suffices hspan : ∀ (B : Over V) (t : Sec M B.left) (q : X), q ∈ B.left →
      ∃ (T : Over V) (k : T ⟶ B), q ∈ T.left ∧
        SiteSections.res M k.left t ∈ Submodule.span (R.obj.obj (op T.left))
          (range (fun j => SiteSections.res M T.hom (g j))) from
    ⟨V,hp,SiteSections.generatingSections_over_of_locally_span _ _ g hspan,
      { finite := inferInstanceAs (Finite I) }⟩
  intro B t q hq
  obtain ⟨T,k,ht,hT⟩ := hg B.hom.le t q hq
  exact ⟨Over.mk (homOfLE (k.trans B.hom.le)),Over.homMk (homOfLE k),ht,hT⟩

end Oka.Stein.Thickening
