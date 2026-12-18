module

public import Oka.AnalyticSpaceLerayCycles

/-! The cokernel of a map into one summand splits as the sum of its own cokernel and the other summand. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart Cartan ComplexStalk StalkModule Horseshoe


namespace LeraySplitting


section
variable {C : Type*} [Category* C] [Abelian C] {S : ShortComplex C}
variable (s : S.Splitting) {A B P : C} {u : A ⟶ S.X₁} {v : S.X₁ ⟶ B} {w : S.X₂ ⟶ P}
variable (l : ExactPair u v) (r : ExactPair (u ≫ S.f) w) [Epi v] [Epi w]

def left : B ⟶ P :=
  l.exact.desc (S.f ≫ w) ((Category.assoc _ _ _).symm.trans r.zero)

def right : P ⟶ B :=
  r.exact.desc (s.r ≫ v) (by rw [Category.assoc,← Category.assoc S.f,s.f_r,Category.id_comp,l.zero])

def second : P ⟶ S.X₃ :=
  r.exact.desc S.g (by rw [Category.assoc,S.zero,comp_zero])

omit [Epi w] in
@[reassoc]
theorem v_left : v ≫ left l r = S.f ≫ w :=
  l.exact.g_desc _ _

omit [Epi v] in
@[reassoc]
theorem w_right : w ≫ right s l r = s.r ≫ v :=
  r.exact.g_desc _ _

@[reassoc]
theorem w_second : w ≫ second r = S.g :=
  r.exact.g_desc _ _

def remainder : ShortComplex C :=
  ShortComplex.mk (left l r) (second r) (by
    rw [← cancel_epi v,v_left_assoc,w_second,S.zero,comp_zero])

def remainderSplit : (remainder l r).Splitting := by
  refine ⟨right s l r,s.s ≫ w,?_,?_,?_⟩
  · change left l r ≫ right s l r = 𝟙 B
    rw [← cancel_epi v,v_left_assoc,w_right,← Category.assoc,s.f_r,Category.id_comp,Category.comp_id]
  · change (s.s ≫ w) ≫ second r = 𝟙 _
    rw [Category.assoc,w_second,s.s_g]
  · change right s l r ≫ left l r + second r ≫ s.s ≫ w = 𝟙 P
    rw [← cancel_epi w,Preadditive.comp_add,w_right_assoc,v_left,w_second_assoc,
      ← Category.assoc,← Category.assoc S.g,← Preadditive.add_comp,s.id,
      Category.id_comp,Category.comp_id]

def remainderIso : P ≅ B ⊞ S.X₃ :=
  (remainderSplit s l r).isoBinaryBiproduct
end
end LeraySplitting
end Oka.Grauert.AnalyticSpace
