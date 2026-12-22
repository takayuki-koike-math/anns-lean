module

public import ANNS.ChapterIII.KazamaCurveStein
public import ANNS.ChapterIII.KazamaCompactTVS

/-! # ANNS III.2.198. The Mayer–Vietoris sequence on the actual compact base -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1290000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Kazama.Suspension.BaseCurve

set_option backward.defeqAttrib.useBackward true
open Set Filter Function Metric ANNS Topology
open scoped Topology
open ANNS.AnnularCauchy Oka.Cauchy
variable {U V : Opens ℂ} {r R s t ρ : ℝ} {u z w a : ℂ}
variable {F G : ℂ × ℂ → ℂ}
open ComplexGeometry ComplexTangent
variable (A : Windows a) {x y : ℂ × ℂ}
variable {C D : Set ℂ}
open ANNS.ChapterII.Ringed ComplexGeometry.AnalyticGeometry
variable (S : Slice a) {g : ℂ → ℂ}
open Oka.Transfer ANNS.ChapterIII.SectionTopology ANNS.ChapterIII.Bumping
open scoped ANNS.ChapterIII.SectionTopology
open ANNS.ChapterIII.Coherence
variable {P Q : Opens (Curve A)}
attribute [local instance] sheafModule

abbrev curveSpace := OkaSpace.analytic (curve_complex A)
abbrev curveModule := SheafOfModules.unit (structureSheaf (curveAtlas A).object)
abbrev B (P : Opens (Curve A)) := Oka.Transfer.Sec (SheafOfModules.unit (curveSpace A).R) P
abbrev curveH (n : ℕ) := Bump.H (curveModule A) (fullOpen A) n
abbrev curveScalar (n : ℕ) : Module ℂ (curveH A n) := Bump.scalars (curveModule A) (fullOpen A) n

attribute [local instance] curveScalar

def readRing (s : B A P) : (curveAtlas A).Ring P := s

def valAt (s : B A P) (v : P) : ℂ := (readRing A s).val v

theorem extB {s t : B A P} (h : ∀ v,valAt A s v = valAt A t v) : s = t :=
  show readRing A s = readRing A t from Subtype.ext (funext h)

theorem valAt_add (s t : B A P) (v : P) : valAt A (s+t) v = valAt A s v + valAt A t v := rfl
theorem valAt_sub (s t : B A P) (v : P) : valAt A (s-t) v = valAt A s v - valAt A t v := rfl
theorem valAt_smul (b : ℂ) (s : B A P) (v : P) : valAt A (b • s) v = b * valAt A s v := rfl

def formB (h : AnalyticOnNhd ℂ g S.D) : B A (area A S) := formSection A S h

theorem formB_at (h : AnalyticOnNhd ℂ g S.D) (hz : z ∈ S.D) :
    valAt A (formB A S h) ⟨q A z,in_area A S hz⟩ = g z := formSection_at A S h hz

abbrev pairB := B A (leftOpen A) × B A (rightOpen A)

def bd : pairB A →ₗ[ℂ] B A (bothOpen A) :=
  -diff (X:=curveSpace A) (curveModule A) _ _

theorem bd_val (f : pairB A) (v : bothOpen A) :
    valAt A (bd A f) v = valAt A f.2 ⟨v.val,v.property.2⟩ - valAt A f.1 ⟨v.val,v.property.1⟩ := by
  rcases f with ⟨s,t⟩
  have e := diff_apply (X:=curveSpace A) (M:=curveModule A) (U:=leftOpen A)
    (V:=rightOpen A) s t
  exact congrArg (fun r => valAt A r v) ((congrArg Neg.neg e).trans (neg_sub _ _))

def connect : B A (bothOpen A) →ₗ[ℂ] curveH A 1 :=
  obstructionLinear (X:=curveSpace A) (curveModule A) (leftOpen A) (rightOpen A)

theorem connect_onto : Surjective (connect A) :=
  onto_linear (X:=curveSpace A) (M:=curveModule A)
    ((coherent_iff_oka (curveModule A)).mp (curve_complex A).coherent)
    ((Bump.open_stein_iff (curve_complex A)).mpr (piece_stein A (leftSlice A)))
    ((Bump.open_stein_iff (curve_complex A)).mpr (piece_stein A (rightSlice A)))

theorem connect_kernel : LinearMap.range (bd A) = LinearMap.ker (connect A) :=
  neg_diff_range (X:=curveSpace A) (curveModule A) (leftOpen A) (rightOpen A)

theorem curve_higher (n : ℕ) (hn : 2 ≤ n) : Subsingleton (curveH A n) :=
  higher_pair (X:=curveSpace A) (M:=curveModule A)
    ((coherent_iff_oka (curveModule A)).mp (curve_complex A).coherent)
    ((Bump.open_stein_iff (curve_complex A)).mpr (piece_stein A (leftSlice A)))
    ((Bump.open_stein_iff (curve_complex A)).mpr (piece_stein A (rightSlice A)))
    ((Bump.open_stein_iff (curve_complex A)).mpr (both_stein A)) n hn

end ANNS.ChapterIII.Kazama.Suspension.BaseCurve
