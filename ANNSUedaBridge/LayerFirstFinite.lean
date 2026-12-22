module

public import ANNSUedaBridge.LayerCoherent
public import ANNSUedaBridge.OrderScale

/-! # ANNS IV.6.13. Finite H¹ of all conormal powers, with the scalar action used on obstruction classes. -/

@[expose] public section
open Set Filter Function CategoryTheory
open scoped Topology Manifold ContDiff
open Ueda Ueda.Geometry Ueda.Formal TopologicalSpace
namespace ANNS.ChapterIV.SmoothCurve
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 4820
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X] {C : Set X} {p : X}


open ANNS.ChapterIV.GermCohomology
open Line.InfinitesimalLayer
namespace Center.Layer
set_option maxHeartbeats 240000
set_option Elab.async false
variable {J : Type} {Ω : Set X} {U V W : Opens C} {n : ℕ} {p : C}


open Opposite Oka.Grauert
attribute [local instance] module

open Oka.Grauert.Serre
open Logarithmic
attribute [local instance] ANNS.ChapterII.OrderedCech.has_ext

def scalarAction (C : Set X) (n : ℕ) :
    Coeff.Scalar (E := fun p : C => R p (n+1)) (degree C n) where
  value p := (jetAction C (n+1)).value p
  regular z := scale_section n z

scoped instance scalarModule (C : Set X) (n : ℕ) : Module ℂ (degree C n).HOne :=
  (scalarAction C n).module

variable (a : Oka.Grauert.Atlas (functions C))

theorem mult_point (z : ℂ) (s : H U n) (q : U) :
    ((mult (sheaf C n) (a.scalars z)).hom.app (op U) s : H U n).val q =
      (scalarAction C n).value q.val z * s.val q := by
  have e := scalar_eq a z
  change ((mult (sheaf C n) (show S (⊤ : Opens C) 0 from a.scalars z)).hom.app (op U) s :
    H U n).val q = _
  rw [e]
  let r : S U 0 := (Ueda.Formal.restriction C 0 (homOfLE (le_top : U ≤ ⊤))) (Line.GlobalJet.const C 0 z)
  exact smul_lift r s q (AnalyticGerm.constant q.val.val z) rfl

theorem mult_compatible (n : ℕ) (z : ℂ) :
    (scalarAction C n).act z ≫ (abelianIso C n).hom =
      (abelianIso C n).hom ≫ mult (sheaf C n) (a.scalars z) := by
  ext U s
  exact Subtype.ext (funext fun q => (mult_point a z (n := n) (U := U.unop) s q).symm)

theorem finiteH [T2Space X] (A : Cover C J Ω) (h : interior C = ∅) (hc : IsCompact C) (n : ℕ) :
    FiniteDimensional ℂ (degree C n).HOne := by
  let _ : CompactSpace C := isCompact_iff_compactSpace.mp hc
  let _ : SecondCountableTopology C := second_countable hc
  let a := atlas A hc
  exact Coeff.Scalar.finiteH a (sheaf C n) (coherent A h hc n) (scalarAction C n)
    (abelianIso C n) (mult_compatible a n)

end Center.Layer

end
end ANNS.ChapterIV.SmoothCurve
