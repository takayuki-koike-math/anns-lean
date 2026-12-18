module

public import Oka.AnalyticSpaceOpenFamily
public import Oka.AnalyticSpacePoint

/-! A family over an analytic space, its points, and the local and global universal properties for representing it. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticSpace
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing RegularSequence AnalyticChart


/-- A contravariant functor of analytic test spaces with a map to a representable functor. -/
structure Problem (Y : AnalyticSpace) where
  Obj : AnalyticSpace → Type
  pull : ∀ {S T : AnalyticSpace}, (S ⟶ T) → Obj T → Obj S
  id : ∀ {T : AnalyticSpace} (a : Obj T), pull (𝟙 T) a = a
  comp : ∀ {S T W : AnalyticSpace} (f : S ⟶ T) (g : T ⟶ W) (a : Obj W),
    pull (f ≫ g) a = pull f (pull g a)
  proj : ∀ {T : AnalyticSpace}, Obj T → (T ⟶ Y)
  natural : ∀ {S T : AnalyticSpace} (f : S ⟶ T) (a : Obj T), proj (pull f a) = f ≫ proj a

namespace Problem
variable {W X Y Z : AnalyticSpace}
variable {T S : AnalyticSpace} {F : Problem Y}

def evaluate (a : F.Obj T) (t : T) : F.Obj pt := F.pull (pointIn t) a

def foot (p : F.Obj pt) : Y := (F.proj p).base star

theorem evaluate_pull (f : S ⟶ T) (a : F.Obj T) (s : S) :
    evaluate (F.pull f a) s = evaluate a (f.base s) := by
  unfold evaluate
  rw [← F.comp, point_unique (pointIn s ≫ f)]
  rfl

theorem evaluate_point (p : F.Obj pt) : evaluate p star = p := by
  have e : pointIn (X := pt) star = 𝟙 pt := (point_unique (𝟙 pt)).symm
  exact (congrArg (fun f => F.pull f p) e).trans (F.id p)

theorem foot_evaluate (a : F.Obj T) (t : T) : foot (evaluate a t) = (F.proj a).base t := by
  unfold foot evaluate
  rw [F.natural]
  rfl

/-- Simultaneous existence and uniqueness of descent along open covering families. -/
def Descent (F : Problem Y) : Prop :=
  ∀ {T : AnalyticSpace} {I : Type} {C : I → AnalyticSpace} (u : ∀ i, C i ⟶ T),
    (∀ i, OpenImmersion (u i)) → (∀ t : T, ∃ i, t ∈ Set.range (u i).base) →
    ∀ a : ∀ i, F.Obj (C i),
      (∀ i j {W : AnalyticSpace} (f : W ⟶ C i) (g : W ⟶ C j),
        f ≫ u i = g ≫ u j → F.pull f (a i) = F.pull g (a j)) →
      ∃! b : F.Obj T, ∀ i, F.pull (u i) b = a i

def Represents (a : F.Obj X) : Prop :=
  ∀ {T : AnalyticSpace} (b : F.Obj T), ∃! f : T ⟶ X, F.pull f a = b

structure Model (F : Problem Y) where
  source : AnalyticSpace
  universal : F.Obj source
  represents : Represents universal

/-- A chart represents precisely the tests projecting to a specified open of the base. -/
structure Chart (F : Problem Y) where
  domain : Opens Y
  source : AnalyticSpace
  universal : F.Obj source
  inside : ∀ x, (F.proj universal).base x ∈ domain
  represents : ∀ {T : AnalyticSpace} (b : F.Obj T), (∀ t, (F.proj b).base t ∈ domain) →
    ∃! f : T ⟶ source, F.pull f universal = b

structure Cover (F : Problem Y) where
  chart : Y → Chart F
  covers : ∀ y, y ∈ (chart y).domain

def LocallyRepresentable (F : Problem Y) : Prop :=
  ∀ y : Y, ∃ c : Chart F, y ∈ c.domain

def LocallyRepresentable.cover (h : F.LocallyRepresentable) : Cover F :=
  ⟨fun y => (h y).choose,fun y => (h y).choose_spec⟩
end Problem
end Oka.Grauert.AnalyticSpace
