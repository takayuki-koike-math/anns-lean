module

public import ANNS.ChapterI.SphereSmoothCurves
public import ANNS.ChapterI.PointMassPrimitive
public import ANNS.ChapterI.ScalarCompactCurrentEquiv

/-! # Exercise I.5: actual Dirac currents on the two-sphere

Appendix p. 868 gives the zero-total-charge criterion. Here an explicit
alternative primitive is the weighted sum of actual integration currents
along smooth curves from a common basepoint. The curves are constructed
from path connectedness and the proved radial smoothing theorem. Thus
this solution does not assume the later Lelong-Poincare formula.
-/

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
open Bundle TopologicalSpace MeasureTheory
open scoped ContDiff Manifold BigOperators

namespace ANNS.SpherePointCurrents
open ManifoldDirac ManifoldCurrents ManifoldExteriorDerivative

def chosenCurve (base p : Sphere) : ℝ → Sphere := (exists_smooth_curve base p).choose

theorem chosenCurve_smooth (base p : Sphere) :
    ContMDiff 𝓘(ℝ,ℝ) 𝓘(ℝ,Model) ∞ (chosenCurve base p) :=
  (exists_smooth_curve base p).choose_spec.1

theorem chosenCurve_zero (base p : Sphere) : chosenCurve base p 0=base :=
  (exists_smooth_curve base p).choose_spec.2.1

theorem chosenCurve_one (base p : Sphere) : chosenCurve base p 1=p :=
  (exists_smooth_curve base p).choose_spec.2.2

variable (A : SmoothBundle.AdaptedCenters (E := Model) (Fin 1 → ℂ) (Trivial Sphere (Fin 1 → ℂ)))
    (K : CompactExhaustion Sphere) {J : Type*} [Fintype J]

def compactPrimitive (base : Sphere) (x : J → Sphere) (a : J → ℂ) :
    StrongDual ℂ (ManifoldDeRham.Space A 1) :=
  weightedCurveCurrent A (fun j ↦ chosenCurve base (x j)) (fun j ↦ chosenCurve_smooth base (x j)) a

theorem compactPrimitive_boundary (base : Sphere) (x : J → Sphere) (a : J → ℂ) :
    compactCurrentD (p := 0) A 1 (compactPrimitive A base x a)=
      pointMassSum A x a-(∑ j,a j) • dirac A base :=
  weightedCurveCurrent_boundary A base x _ _
    (fun j ↦ chosenCurve_zero base (x j)) (fun j ↦ chosenCurve_one base (x j)) a

def pointMass (p : Sphere) : Current A K 0 := scalarCompactCurrentEquiv A K 0 (dirac A p)

theorem pointMass_apply (p : Sphere) (α : ManifoldCompactDeRham.Space A K 0) :
    pointMass A K p α=ManifoldZeroCohomology.value A α.val p := rfl

def massSum (x : J → Sphere) (a : J → ℂ) : Current A K 0 := ∑ j,a j • pointMass A K (x j)

theorem massSum_eq (x : J → Sphere) (a : J → ℂ) :
    massSum A K x a=scalarCompactCurrentEquiv A K 0 (pointMassSum A x a) := by
  simp only [massSum,pointMassSum,map_sum,map_smul,pointMass]

def primitive (base : Sphere) (x : J → Sphere) (a : J → ℂ) : Current A K 1 :=
  scalarCompactCurrentEquiv A K 1 (compactPrimitive A base x a)

theorem primitive_boundary (base : Sphere) (x : J → Sphere) (a : J → ℂ) :
    currentD (p := 0) A K 1 (primitive A K base x a)=
      massSum A K x a-(∑ j,a j) • pointMass A K base := by
  rw [primitive,← scalarCompactCurrentEquiv_d,compactPrimitive_boundary,massSum_eq]
  apply ContinuousLinearMap.ext
  intro α
  rfl

theorem primitive_apply (base : Sphere) (x : J → Sphere) (a : J → ℂ)
    (α : ManifoldCompactDeRham.Space A K 1) :
    primitive A K base x a α=∑ j,a j *
      ∫ z in SimplexCurrents.simplex 1,
        ManifoldSimplexCurrents.scalarForm A α.val (chosenCurve base (x j) (z 0))
          (fun i ↦ mfderiv 𝓘(ℝ,Fin 1 → ℝ) 𝓘(ℝ,Model)
            (fun y ↦ chosenCurve base (x j) (y 0)) z (Pi.single i 1)) := by
  rw [primitive,scalarCompactCurrentEquiv_apply]
  change (∑ j,a j • curveCurrent A (chosenCurve base (x j)) (chosenCurve_smooth base (x j))) α.val=_
  simp only [sum_apply,smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [curveCurrent,ManifoldSimplexCurrents.current_apply]
  rfl

theorem primitive_solution (base : Sphere) (x : J → Sphere) (a : J → ℂ) (ha : (∑ j,a j)=0) :
    currentD (p := 0) A K 1 (primitive A K base x a)=massSum A K x a := by
  rw [primitive_boundary,ha]
  apply ContinuousLinearMap.ext
  intro α
  change massSum A K x a α-(0 : ℂ)*pointMass A K base α=massSum A K x a α
  ring

theorem exists_primitive_iff (x : J → Sphere) (a : J → ℂ) :
    (∃ T : Current A K 1,currentD (p := 0) A K 1 T=massSum A K x a) ↔ (∑ j,a j)=0 := by
  constructor
  · rintro ⟨T,hT⟩
    apply total_charge_necessary A x a ((scalarCompactCurrentEquiv A K 1).symm T)
    apply (scalarCompactCurrentEquiv A K 0).injective
    rw [scalarCompactCurrentEquiv_d,ContinuousLinearEquiv.apply_symm_apply,← massSum_eq]
    exact hT
  · intro ha
    let base : Sphere := Classical.choice inferInstance
    exact ⟨primitive A K base x a,primitive_solution A K base x a ha⟩

theorem integer_exists_primitive_iff (x : J → Sphere) (a : J → ℤ) :
    (∃ T : Current A K 1,currentD (p := 0) A K 1 T=massSum A K x (fun j ↦ (a j : ℂ))) ↔
      (∑ j,a j)=0 := by
  rw [exists_primitive_iff]
  constructor <;> intro h <;> exact_mod_cast h

theorem integer_primitive_solution (base : Sphere) (x : J → Sphere) (a : J → ℤ)
    (ha : (∑ j,a j)=0) :
    currentD (p := 0) A K 1 (primitive A K base x (fun j ↦ (a j : ℂ)))=
      massSum A K x (fun j ↦ (a j : ℂ)) :=
  primitive_solution A K base x _ (by exact_mod_cast ha)

end ANNS.SpherePointCurrents
