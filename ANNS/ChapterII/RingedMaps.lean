module

public import ANNS.ChapterII.RingedExamples

/-! # II.3.97. Morphisms of complex function sheaves and pullback by a smooth map -/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace ANNS.ChapterII.Ringed

open scoped ContDiff Manifold

namespace Functions
variable {X Y : TopCat.{0}} (P : Functions X) (Q : Functions Y)
    (f : X ⟶ Y) (hf : ∀ (g : Y → ℂ) (x : X), Q.good g (f x) → P.good (g ∘ f) x)

abbrev pre (V : Opens Y) := (Opens.map f).obj V

include hf in
def pull (V : Opens Y) : Q.ring V →+* P.ring (pre f V) where
  toFun s := ⟨fun x ↦ s.val ⟨f x.val,x.property⟩,by
    intro x
    obtain ⟨W,hw,i,g,hg⟩ := s.property ⟨f x.val,x.property⟩
    let j : pre f W ⟶ pre f V := (Opens.map f).map i
    refine ⟨pre f W,hw,j,g ∘ f,?_⟩
    intro y
    exact ⟨hf g y.val (hg ⟨f y.val,y.property⟩).1,(hg ⟨f y.val,y.property⟩).2⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

include hf in
def pullHom : P.lrs.toPresheafedSpace ⟶ Q.lrs.toPresheafedSpace where
  base := f
  c := { app := fun U ↦ CommRingCat.ofHom (pull P Q f hf U.unop)
         naturality := fun _ _ _ ↦ rfl }

include hf in
theorem stalk_eval (x : X) :
    (pullHom P Q f hf).stalkMap x ≫ P.eval x = Q.eval (f x) := by
  apply TopCat.Presheaf.stalk_hom_ext
  intro U hx
  rw [PresheafedSpace.stalkMap_germ_assoc]
  ext a
  exact (P.eval_germ (pre f U) x hx (pull P Q f hf U a)).trans (Q.eval_germ U (f x) hx a).symm

include hf in
def morphism : P.object ⟶ Q.object := by
  refine ⟨⟨pullHom P Q f hf,fun x ↦ ?_⟩,fun _ ↦ rfl⟩
  constructor
  intro a ha
  apply (Q.unit_iff (f x) a).mpr
  have he := ConcreteCategory.congr_hom (stalk_eval P Q f hf x) a
  exact he ▸ (P.unit_iff x _).mp ha

variable {P Q} in
theorem sharp_value (a : P.object ⟶ Q.object) (V : Opens Y) (s : Q.ring V)
    (x : pre a.val.base V) :
    (show P.ring (pre a.val.base V) from a.val.c.app (op V) s).val x =
      s.val ⟨a.val.base x.val,x.property⟩ :=
  (P.value_point x _).symm.trans ((LocRingSpC.remark_3_95 a (V := V) x s).trans
    (Q.value_point _ s))

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [ChartedSpace H X] [ChartedSpace H' Y]

def smoothMap {g : X → Y} (hg : ContMDiff I J ∞ g) :
    example_3_97 I X ⟶ example_3_97 J Y :=
  morphism (smooth I X) (smooth J Y) (TopCat.ofHom ⟨g,hg.continuous⟩)
    (fun _ x h ↦ ContMDiffAt.comp x h (hg x))

end Functions
end ANNS.ChapterII.Ringed
