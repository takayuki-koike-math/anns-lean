module

public import ANNSUedaBridge.CompletionLinear
public import ANNSUedaBridge.GlobalJetSpace

/-! # ANNS IV.3.2 and IV.3.7, degree zero. Analytic and completed global sections with their actual scalar actions -/

@[expose] public section
open Set Function TopologicalSpace Filter Topology
namespace ANNS.ChapterIV.JetTopology
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 880000
set_option synthInstance.maxHeartbeats 270000
set_option Elab.async false
open Ueda Ueda.Geometry Ueda.Formal CategoryTheory Opposite
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer AnalyticGerm FormalCoefficient Logarithmic
open scoped ContDiff Manifold Topology
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {C : Set X} {U V : Opens C} {m n k : ℕ}
open JetSystem
open scoped ANNS.ChapterIV.SmoothCurve.Line.GlobalJet
namespace GlobalSections

@[instance_reducible] def scalars {Y : Type} [TopologicalSpace Y] {E : Y → Type} [∀ y,CommRing (E y)]
    {P : Coeff E} (s : Coeff.Scalar P) : Module ℂ (P.group ⊤) where
  smul z x := ⟨fun p => s.value p.val z * x.val p,s.regular z x.property⟩
  one_smul x := Subtype.ext (funext fun p => by
    change s.value p.val 1 * x.val p = _
    rw [map_one,one_mul])
  mul_smul z w x := Subtype.ext (funext fun p => by
    change s.value p.val (z*w) * x.val p = s.value p.val z * (s.value p.val w * x.val p)
    rw [map_mul,mul_assoc])
  smul_zero z := Subtype.ext (funext fun p => mul_zero (s.value p.val z))
  smul_add z x y := Subtype.ext (funext fun p => mul_add (s.value p.val z) (x.val p) (y.val p))
  add_smul z w x := Subtype.ext (funext fun p => by
    change s.value p.val (z+w) * x.val p = s.value p.val z * x.val p + s.value p.val w * x.val p
    rw [map_add,add_mul])
  zero_smul x := Subtype.ext (funext fun p => by
    change s.value p.val 0 * x.val p = 0
    rw [map_zero,zero_mul])

abbrev Along (C : Set X) := ↥((convergent C).group ⊤)
abbrev Completion (C : Set X) := ↥((completed C).group ⊤)
abbrev Thick (C : Set X) (n : ℕ) := Line.GlobalJet.Space C n

scoped instance onAlong (C : Set X) : Module ℂ (Along C) := scalars (holAction C)
scoped instance onCompletion (C : Set X) : Module ℂ (Completion C) := scalars (seriesAction C)

def atPoint (p : C) : Along C →+ Stalk p.val where
  toFun x := x.val ⟨p,trivial⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ext {f g : Along C} (e : ∀ p : C,atPoint p f = atPoint p g) : f = g :=
  Subtype.ext (funext fun p => e p.val)

theorem atPoint_smul (z : ℂ) (f : Along C) (p : C) :
    atPoint p (z • f) = AnalyticGerm.constant p.val z * atPoint p f := rfl

end GlobalSections
end
end ANNS.ChapterIV.JetTopology
