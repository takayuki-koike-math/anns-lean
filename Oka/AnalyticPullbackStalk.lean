module

public import Oka.AnalyticPullbackProjections
public import Oka.ProductGermExtension

/-! The local ring maps in the analytic pullback and the exact compatibility condition on a pair of maps to a third ring. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.AnalyticPullback
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm RegularSequence Cartesian
variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {A : Functions X} {B : Functions Y} {C : Functions Z}
variable {f : TopCat.of X ⟶ TopCat.of Y} {r : TopCat.of Z ⟶ TopCat.of Y}
variable (u : Grauert.Map A B f) (v : Grauert.Map C B r)
variable (a : Atlas A) (c : Atlas C)
variable [T2Space Y] (b : Atlas B)
variable (p : space u v a c) {D : Type} [Ring D]

abbrev ringAt := stalk (sheaf u v a c) p

abbrev fromFirst : baseStalk A p.val.1 →+* ringAt u v a c p :=
  pullAt (topMap u v a c b) p

abbrev fromSecond : baseStalk C p.val.2 →+* ringAt u v a c p :=
  pullAt (vertical u v a c b) p

theorem fromFirst_eq (s : baseStalk A p.val.1) :
    fromFirst u v a c b p s =
      quotient u v a c b p (ProductGerm.fst a c p.val.1 p.val.2 s) :=
  first_stalk u v a c b p s

theorem fromSecond_eq (s : baseStalk C p.val.2) :
    fromSecond u v a c b p s =
      quotient u v a c b p (ProductGerm.snd a c p.val.1 p.val.2 s) :=
  second_stalk u v a c b p s

/-- Working with common representatives avoids transporting germs between
the two equal but differently written base points. -/
def Compatible (α : baseStalk A p.val.1 →+* D) (β : baseStalk C p.val.2 →+* D) : Prop :=
  ∀ (H : Y → ℂ) (s : baseStalk B (f p.val.1)) (t : baseStalk B (r p.val.2)),
    Rep B s H → Rep B t H → α (onStalk u p.val.1 s) = β (onStalk v p.val.2 t)

variable {α : baseStalk A p.val.1 →+* D} {β : baseStalk C p.val.2 →+* D}

omit [T2Space Y] in
theorem compatible_ker (θ : ProductGerm.P a c p.val.1 p.val.2 →+* D)
    (l : ∀ s, θ (ProductGerm.fst a c p.val.1 p.val.2 s) = α s)
    (q : ∀ t, θ (ProductGerm.snd a c p.val.1 p.val.2 t) = β t) :
    ideal u v a c p.val ≤ RingHom.ker θ ↔ Compatible u v a c p α β := by
  have e (s : baseStalk B (f p.val.1)) (t : baseStalk B (r p.val.2)) :
      θ (onStalk (alongLeft u a c) p.val s) =
      θ (onStalk (alongRight v a c) p.val t) ↔
        α (onStalk u p.val.1 s) = β (onStalk v p.val.2 t) := by
    rw [alongLeft,alongRight,onStalk_comp,onStalk_comp]
    exact iff_of_eq (congrArg₂ Eq (l _) (q _))
  refine (AnalyticEqualizer.to_ker _ _ (AnalyticEqualizer.agree _ _ p) θ).trans ?_
  exact ⟨fun h H s t m n => (e s t).mp (h H s t m n),
    fun h H s t m n => (e s t).mpr (h H s t m n)⟩

include b in
omit [T2Space Y] in
theorem scalar_eq (h : Compatible u v a c p α β) (z : ℂ) :
    α (scalar a p.val.1 z) = β (scalar c p.val.2 z) := by
  rw [← onStalk_scalar u a b,← onStalk_scalar v c b]
  exact h _ _ _ (rep_const b z) (rep_const b z)
end Oka.Grauert.AnalyticPullback
