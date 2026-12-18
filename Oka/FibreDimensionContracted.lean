module

public import Oka.FibreDimensionExcessSupport

/-! Only contracted components of full dimension can contribute to the highest direct image. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace.FibreDimension
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf AnalyticSpace StalkRing RegularSequence AnalyticDimension AnalyticSets
variable {X Y Z : AnalyticSpace} {I J : Type} [Fintype I] [Fintype J]
variable {W : AnalyticSpace} {x : X} {y : Y} {z : Z} {w : W}
variable {k n d m : ℕ} {P Q : ClosedIdeal X} {f : X ⟶ Y}
variable {E F L : Set X} {D : Set Y} {q : ℕ}

/-- The top jump can be detected component by component, including components
that meet without being disjoint. -/
theorem top_jump (a : AnalyticSubset X.A E) (b : Bounded X.A E q) (y : Y) :
    y ∈ jumpOn f E q ↔ ∃ F ∈ components X.A E, PureDim X.A F q ∧ f.base '' F = {y} := by
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨F,c,w⟩ := component_through f a hx
    have d := b.subset c.1.2.2
    have v := constant_of_maximal c.1.1 c.1.2.1 d w
    refine ⟨F,c,?_,?_⟩
    · intro z hz
      have l := localDim_mono X.A (p := x)
        (Eventually.of_forall fun _ h => (show _ ∈ F ∩ fibreSet f x from h).1)
      rw [AnalyticDimension.pure X.atlas c.1.1 c.1.2.1 hz w.1]
      exact le_antisymm (d x w.1) (w.2.trans l)
    · ext z
      exact ⟨by rintro ⟨u,hu,rfl⟩; exact v u hu,
        fun hz => ⟨x,w.1,(Set.mem_singleton_iff.mp hz).symm⟩⟩
  rintro ⟨F,c,d,w⟩
  obtain ⟨x,hx⟩ := c.1.2.1.1
  have v : ∀ z ∈ F, f.base z = y := fun z hz =>
    Set.mem_singleton_iff.mp (w ▸ Set.mem_image_of_mem f.base hz : f.base z ∈ {y})
  refine ⟨x,onSet_mono f c.1.2.2 q ⟨hx,?_⟩,v x hx⟩
  have e : F ∩ fibreSet f x = F := inter_eq_left.mpr fun z hz => (v z hz).trans (v x hx).symm
  rw [e,d x hx]

theorem top_vanish {M : SheafOfModules.{0} X.R} (a : AnalyticSubset X.A E)
    (h : IsProperMap (fun x : E => f.base x.val))
    (m : Coherent X.R M) (i : moduleSupport M ⊆ E) (b : Bounded X.A E q)
    (v : ∀ F ∈ components X.A E, PureDim X.A F q → ¬ (f.base '' F).Subsingleton) :
    IsZero ((image f q).obj M) := by
  apply Leray.zero_support.mpr
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨F,c,l,k⟩ := (top_jump a b y).mp (support_in h m i q hy)
  exact v F c l (k.symm ▸ Set.subsingleton_singleton)
end Oka.Grauert.AnalyticSpace.FibreDimension
