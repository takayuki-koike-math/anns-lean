module

public import ANNS.ChapterIII.PluriharmonicAtlas
public import ANNS.ChapterIII.AtlasLinearMaps

/-! # ANNS III.2.75. Holomorphic summands, anti-holomorphic summands, real and imaginary parts in charts. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 240000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
namespace ANNS.ChapterIII.ComplexGeometry

open AlgebraicGeometry ANNS.ChapterII ANNS.ChapterII.Ringed ComplexTangent Filter Set
open scoped Topology Manifold ContDiff Classical

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {n m k : ℕ}
namespace Atlas

open ANNS.ChapterIII.Pluriharmonic
open scoped ComplexConjugate

variable {A : Atlas X} {B : Atlas Y} {F : X → Y} {a : Chart X} {b : Chart Y}
  {x : X} {f g : X → ℂ} {h : Y → ℂ} {U V : Set X}

theorem Good.pluri (h : A.Good f x) : A.PluriharmonicAt f x := holomorphic h

theorem AntiholomorphicAt.pluri (h : A.AntiholomorphicAt f x) : A.PluriharmonicAt f x :=
  antiholomorphic h

theorem PluriharmonicAt.add (h : A.PluriharmonicAt f x) (k : A.PluriharmonicAt g x) :
    A.PluriharmonicAt (f + g) x := At.add h k

theorem PluriharmonicAt.sub (h : A.PluriharmonicAt f x) (k : A.PluriharmonicAt g x) :
    A.PluriharmonicAt (f - g) x := At.sub h k

theorem PluriharmonicAt.smul (c : ℂ) (h : A.PluriharmonicAt f x) :
    A.PluriharmonicAt (c • f) x := At.smul c h

theorem PluriharmonicAt.conjugate (h : A.PluriharmonicAt f x) :
    A.PluriharmonicAt (fun y ↦ conj (f y)) x := At.conjugate h

theorem pluri_parts :
    A.PluriharmonicAt f x ↔ A.PluriharmonicAt (fun y ↦ ((f y).re : ℂ)) x ∧
      A.PluriharmonicAt (fun y ↦ ((f y).im : ℂ)) x :=
  parts

theorem Good.real_pluri (h : A.Good f x) :
    A.PluriharmonicAt (fun y ↦ ((f y).re : ℂ)) x := (pluri_parts.mp h.pluri).1

theorem Good.imag_pluri (h : A.Good f x) :
    A.PluriharmonicAt (fun y ↦ ((f y).im : ℂ)) x := (pluri_parts.mp h.pluri).2

theorem pluri_chart_on (ha : A.Admits a) :
    A.PluriharmonicOn f U →
      On (a.e.target ∩ a.e.symm ⁻¹' U) (f ∘ a.e.symm) := by
  intro h z hz
  have hu := (pluri_iff ha (a.e.map_target hz.1)).mp (h _ hz.2)
  unfold PluriIn at hu
  rwa [a.e.right_inv hz.1] at hu

theorem pluri_plain {v : H n → ℂ} {t : H n} :
    (plain n).PluriharmonicAt v t ↔ At v t := Iff.rfl

end Atlas

end ANNS.ChapterIII.ComplexGeometry
