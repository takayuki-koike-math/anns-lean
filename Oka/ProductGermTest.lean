module

public import Oka.ProductGermSlices
public import Oka.AnalyticGermCoordinates

/-! Parametrizations as tests for the product sheaf, and analytic representatives in the ambient product. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.ProductGerm
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf StalkRing Normalize AnalyticGerm Cartesian
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable (a : Atlas A) (b : Atlas B) {x : X} {y : Y}
variable {I J : Type} {f : X → ℂ} {g : Y → ℂ} {H : X × Y → ℂ}

theorem as_test [Fintype I] {Z : Set (I → ℂ)} {u : X → I → ℂ} {w : (I → ℂ) → X}
    (m : Param A Z u w x) : Test A x u := by
  refine ⟨m.cont,?_⟩
  intro U h s
  obtain ⟨F,hF,e⟩ := (m.represent _).mp (sectionFn_hol s h)
  refine ⟨F,hF,?_⟩
  filter_upwards [e] with z hz k
  exact (sectionFn_apply s k).symm.trans hz

variable [Fintype I] [Fintype J] {Z : Set (I → ℂ)} {T : Set (J → ℂ)}
variable {u : X → I → ℂ} {w : (I → ℂ) → X} {v : Y → J → ℂ} {r : (J → ℂ) → Y}

theorem ambient {s : P a b x y} (h : Rep (product a b) s H)
    (m : Param A Z u w x) (n : Param B T v r y) :
    ∃ F : (I → ℂ) × (J → ℂ) → ℂ, AnalyticAt ℂ F (u x,v y) ∧
      H =ᶠ[𝓝 (x,y)] F ∘ Cartesian.pair u v := by
  obtain ⟨U,hu,t,_,e⟩ := h
  obtain ⟨F,hF,k⟩ := regular a b t ⟨(x,y),hu⟩ (as_test m) (as_test n)
  refine ⟨F,hF,?_⟩
  filter_upwards [U.isOpen.mem_nhds hu,k] with z hz h'
  exact (e ⟨z,hz⟩).symm.trans (h' hz)

theorem slice_vector (m : Param A Z u w x) (y : Y) (z : J → ℂ) :
    VectorHol (product a b) (x,y) (fun q => (u q.1,z)) := by
  intro l
  let i := ContinuousLinearMap.inl ℂ (I → ℂ) (J → ℂ)
  have e := pull_vector (fstMap a b) (x := (x,y)) m.coordinates (l.comp i)
  refine (e.add (hol_const (Cartesian.atlas a b) (l (0,z)))).congr ?_
  refine Eventually.of_forall fun q => ?_
  change l (u q.1,0) + l (0,z) = l (u q.1,z)
  rw [← map_add]
  simp
end Oka.Grauert.ProductGerm
