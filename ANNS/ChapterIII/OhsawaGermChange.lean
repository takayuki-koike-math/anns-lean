module

public import ANNS.ChapterIII.OhsawaGlobalDefiner

/-! # ANNS III.2.192. Simultaneous chart change of gradient, Levi form and background metric. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2550000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Ohsawa.Hartogs

set_option maxRecDepth 4500
set_option backward.defeqAttrib.useBackward true
open ComplexTangent ComplexGeometry Filter Set Function
open OneOne Hypersurface Defining Jet Plurisubharmonic Plurisubharmonic.Chain
open HolBundle HolBundle.Presentation Hodge
open scoped ContDiff Manifold Topology ComplexOrder ComplexConjugate Matrix
variable {n : ℕ} {X : Type} [TopologicalSpace X] {A : Atlas X} {b : A.Pure n}
variable {G M N : OneOne.Mat n} (g : Fundamental.Metric b)
variable {x : X} {ψ φ : X → ℝ} {t q : ℝ} {K : Set X}
variable {f : H n → ℝ} {z v : H n} {r a c : ℝ}
open Nemirovski
variable {Ω : Opens X} {ρ σ : X → ℝ} {y : X} {a : OpenPartialHomeomorph X (H n)}
local notation "∂₀" Ω:arg => frontier (Ω : Set X)
open Atlas Atlas.Pure
variable {j : OpenPartialHomeomorph X (H n)}

def shift (a j : OpenPartialHomeomorph X (H n)) (x : X) :=
  fderiv ℂ (between a j) (a x)

theorem shifted_germ (m : x ∈ a.source) (k : x ∈ j.source) (φ : X → ℝ) :
    Hypersurface.lift (φ ∘ a.symm) =ᶠ[𝓝 (a x)]
      Hypersurface.lift (φ ∘ j.symm) ∘ between a j := by
  filter_upwards [(a.tendsto_symm m).eventually (j.eventually_left_inverse k)] with z hz
  exact congrArg (fun y => (φ y:ℂ)) hz.symm

theorem coord_smooth (h : A.RealCAt ∞ φ x) (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source) :
    ContDiffAt ℝ 2 (φ ∘ a.symm) (a x) :=
  ((Atlas.realC_iff ha m).mp h).of_le (by simp)

theorem del_shift (h : A.RealCAt ∞ φ x) (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source)
    (hj : A.Admits ⟨n,j⟩) (k : x ∈ j.source) (v : H n) :
    del (φ ∘ a.symm) (a x) v = del (φ ∘ j.symm) (j x) (shift a j x v) := by
  have d := (coord_smooth h hj k).differentiableAt (by simp)
  have e : DifferentiableAt ℝ (Hypersurface.lift (φ ∘ j.symm)) (between a j (a x)) := by
    rw [trans_at m]
    exact Complex.ofRealCLM.differentiableAt.comp _ d
  change Wirtinger.D _ _ _ = Wirtinger.D _ _ _
  rw [Wirtinger.D_congr (shifted_germ m k φ),
    Wirtinger.D_chain e ((transition ha hj).forward _ (at_point m k)).differentiableAt,trans_at m]
  rfl

theorem form_shift (h : A.RealCAt ∞ φ x) (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source)
    (hj : A.Admits ⟨n,j⟩) (k : x ∈ j.source) (v : H n) :
    Hypersurface.form (φ ∘ a.symm) (a x) v v =
    Hypersurface.form (φ ∘ j.symm) (j x) (shift a j x v) (shift a j x v) := by
  have e : ContDiffAt ℝ 2 (Hypersurface.lift (φ ∘ j.symm)) (between a j (a x)) := by
    rw [trans_at m]
    exact smooth_lift (coord_smooth h hj k)
  rw [Hypersurface.form,Levi.levi_congr (shifted_germ m k φ),
    Levi.levi_comp e ((transition ha hj).forward _ (at_point m k)),trans_at m]
  rfl

theorem Q_shift (h : A.RealCAt ∞ φ x) (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source)
    (hj : A.Admits ⟨n,j⟩) (k : x ∈ j.source) (v : H n) :
    Q (Strict.matrix (φ ∘ a.symm) (a x)) v =
      Q (Strict.matrix (φ ∘ j.symm) (j x)) (shift a j x v) := by
  rw [Q_levi (coord_smooth h ha m),Q_levi (coord_smooth h hj k),form_shift h ha m hj k]

theorem metric_shift (ha : A.Admits ⟨n,a⟩) (m : x ∈ a.source)
    (hj : A.Admits ⟨n,j⟩) (k : x ∈ j.source) (v : H n) :
    Q (b.matrixIn g.val a (a x)) v = Q (b.matrixIn g.val j (j x)) (shift a j x v) := by
  rw [Q,b.matrix_change _ ha hj (at_point m k),NormalCoordinates.h_pullMetric,trans_at m]
  rfl

end ANNS.ChapterIII.Ohsawa.Hartogs
