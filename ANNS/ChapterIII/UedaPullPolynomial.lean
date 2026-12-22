module

public import ANNS.ChapterIII.UedaAdaptedChart

/-! # ANNS V.4.6. Tangential harmonicity of the full polynomial in the adapted chart -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2630000
set_option synthInstance.maxHeartbeats 220000

open scoped Classical
namespace ANNS.ChapterIII.UedaLevi

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 7600
open TopologicalSpace ANNS ANNS.ChapterII ComplexGeometry ComplexTangent
open Atlas Filter Set Wirtinger Levi NormalJet NormalJet.Patches
open AnalyticGeometry.Intersection.CurveChange
open scoped Topology Manifold ContDiff ComplexConjugate
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {S : Set X}
    {J : Type} {m k : ℕ} {B : IsSubmanifold A S} {P : Patches A S J 1}
    {x : X} {z : S} {i : J} {t ε δ : ℝ}

namespace PolarJets

variable (R : PolarJets B P m)

theorem flat_lift {v : S → ℂ} (hv : B.atlas.PluriharmonicOn v (P.U i))
    (hi : z ∈ P.U i) :
    Plane.Flat (adapted P i z.val) ((v ∘ P.proj i) ∘ (adapted P i).symm) := by
  obtain ⟨p,q,hp,hq,he⟩ := P.split B i hv
  have ha := pull_good (admitted hi) (P.lift_good B hi (hp _ hi))
  have hb := pull_good (admitted hi)
    (P.lift_good B hi (f := fun u => conj (q u)) (hq _ hi))
  apply ((Plane.Flat.holomorphic ha).add (Plane.Flat.holomorphic hb).conjugate).congr
  have hn := (P.cont hi).eventually ((P.U i).isOpen.eventually_mem (by rwa [P.here hi]))
  filter_upwards [((adapted P i).tendsto_symm (admitted hi)).eventually hn] with y hy
  simp only [Function.comp_apply,he hy,Pi.add_apply,starRingEnd_self_apply]

def lower (i : J) := R.u i ∘ (adapted P i).symm
def rest (i : J) := R.E i ∘ (adapted P i).symm
def regularPart (i : J) (y : ℂ × ℂ) := -R.lower i y + R.rest i y

theorem polynomial (hi : z ∈ P.U i) :
    Plane.Flat (adapted P i z.val) (R.lower i) := by
  let c (a b : ℕ) := (R.c i a b ∘ P.proj i) ∘ (adapted P i).symm
  let mon (a b : ℕ) (y : ℂ × ℂ) := c a b y * y.2^a * (conj y.2)^b
  let s := Finset.range (m+1)
  have h : Plane.Flat (adapted P i z.val) (fun y => ∑ a ∈ s, ∑ b ∈ s, mon a b y) :=
    Plane.Flat.sum s (fun a y => ∑ b ∈ s, mon a b y) fun a _ =>
      Plane.Flat.sum s (mon a) fun b _ =>
        (flat_lift ((R.pluri i).pluri a b) hi).term a b
  apply h.congr
  filter_upwards [pull_w (admitted hi)] with y hy
  change P.w i ((adapted P i).symm y) = y.2 at hy
  simp only [lower,Function.comp_apply,R.equation,Coeff.eval,hy]
  rfl

theorem remainder (hi : z ∈ P.U i) :
    ContDiffAt ℝ 2 (R.rest i) (adapted P i z.val) ∧
      Plane.TangentOrder (adapted P i z.val) (m+1) (R.rest i) :=
  Plane.remainder (R.error i z hi) ((adapted P i).tendsto_symm (admitted hi))
    (fun _ hf => (pull_smooth (admitted hi) hf).of_le (by simp)) (pull_w (admitted hi))

theorem order (hi : z ∈ P.U i) :
    Plane.TangentOrder (adapted P i z.val) (m+1) (R.regularPart i) :=
  Plane.correction (R.polynomial hi) (R.remainder hi).2 (R.remainder hi).1

end PolarJets

end ANNS.ChapterIII.UedaLevi
