module

public import ANNSUedaBridge.NeighborhoodModelCategory

/-! # ANNS IV.1.1–6. Evaluation of a germ along a map supported on the center -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1550000
set_option synthInstance.maxHeartbeats 260000
set_option Elab.async false

open scoped Classical
open CategoryTheory Opposite AlgebraicGeometry
open ANNS.ChapterII Ringed ANNS.ChapterIII ComplexGeometry AnalyticGeometry
open QuotientCoherence Coherence LocRingSpC
open Cartier.Pullback Resolution
open JetTopology.FormalPrinciple.Change

attribute [local instance] OpenLift.incl_open

namespace ANM

variable {R S T L : LocRingSpC} {A B C D : ANM}
    {U V W : Opens R.space}

/-- The test space may be nonreduced. Only its underlying map is required
to have image in the support. -/
def Centered (A : ANM) (a : T ⟶ A.X) : Prop := ∀ x, a.val.base x ∈ A.support

variable {a : T ⟶ A.X}

theorem Centered.inside (h : A.Centered a) (f : Rep A B) : Inside a f.dom :=
  fun x => f.covers (h x)

theorem Centered.pre (h : A.Centered a) (b : R ⟶ T) : A.Centered (b ≫ a) :=
  fun x => h (b.val.base x)

theorem Rep.Agree.acts {f g : Rep A B} (e : f.Agree g) (h : A.Centered a) :
    f.acts a (h.inside f) = g.acts a (h.inside g) := by
  obtain ⟨U,c,r⟩ := Rep.agree_iff.mp e
  exact r a (fun p => c (h p)) _ _

def act (f : A ⟶ B) (a : T ⟶ A.X) (h : A.Centered a) : T ⟶ B.X :=
  Quotient.liftOn (show Germ A B from f) (fun g => g.acts a (h.inside g))
    (fun _ _ e => Rep.Agree.acts e h)

theorem Rep.arrow_act (f : Rep A B) (h : A.Centered a) :
    act f.arrow a h = f.acts a (h.inside f) := rfl

theorem act_pre (f : A ⟶ B) (h : A.Centered a) (b : R ⟶ T) :
    act f (b ≫ a) (h.pre b) = b ≫ act f a h := by
  obtain ⟨g,rfl⟩ := representative f
  exact g.acts_pre a _ b

theorem act_respects (f : A ⟶ B) (h : A.Centered a) : Respects A.I B.I a (act f a h) := by
  obtain ⟨g,rfl⟩ := representative f
  exact g.respects_acts a (h.inside g)

theorem act_center (f : A ⟶ B) (h : A.Centered a) : B.Centered (act f a h) :=
  fun p => (act_respects f h).support p (h p)

theorem act_congr (f : A ⟶ B) {b : T ⟶ A.X} (h : A.Centered a) (k : A.Centered b)
    (e : a = b) : act f a h = act f b k := by
  subst b
  rfl

theorem act_id (h : A.Centered a) : act (𝟙 A) a h = a :=
  Rep.acts_identity a (h.inside (Rep.identity A))

theorem act_comp (f : A ⟶ B) (g : B ⟶ C) (h : A.Centered a) :
    act (f ≫ g) a h = act g (act f a h) (act_center f h) := by
  obtain ⟨u,rfl⟩ := representative f
  obtain ⟨v,rfl⟩ := representative g
  exact u.acts_comp v a (h.inside (u.comp v))

end ANM
end
end ANNS.ChapterIV