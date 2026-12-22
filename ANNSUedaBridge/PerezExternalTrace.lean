module

public import ANNSUedaBridge.PerezCommonBranch
public import ANNSUedaBridge.PerezReflected
public import ANNS.ChapterIII.PerezNormalizedExterior
public import ANNS.ChapterIII.PerezRotationDynamics
public import ANNS.ChapterIII.CircleRotationHomeomorph

/-! # ANNS III.3.23(ii). Circle maps and both local extensions -/

@[expose] public section
noncomputable section
open Function Set Metric Filter TopologicalSpace
open scoped Topology Classical
open ANNS.AnnularCauchy

namespace ANNS.ChapterIII.Dynamics.Perez

/-- The two germs at the circle supplied by III.3.20. The radius need not
be bounded away from one along the approximating sequence. -/
structure CirclePair where
  map : Circle ≃ₜ Circle
  positive : PreservesUnitOrientation map
  direct : ℂ → ℂ
  inverse : ℂ → ℂ
  front : Collar.Extends map direct
  back : Collar.Extends map.symm inverse

namespace CirclePair
variable {f h : OpenPartialHomeomorph ℂ ℂ} {K W : Set ℂ}

def Represents (p : CirclePair) (f h : OpenPartialHomeomorph ℂ ℂ) : Prop :=
  ∃ s : ℝ, 1 < s ∧ ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < s →
    p.direct z = CircleKAM.exteriorMap f h z

def number (p : CirclePair) : AddCircle (1 : ℝ) := unitRotationNumber p.positive

theorem of_exterior (hh : ExteriorHolomorphic K h)
    (hk : IsCompact K) (hn : K.Nonempty) (ho : IsOpen W)
    (hs : K ⊆ W) (hw : W ⊆ f.source) (hf : AnalyticOnNhd ℂ f W)
    (he : f '' K = K) : ∃ p : CirclePair, p.Represents f h := by
  have hfi : AnalyticOnNhd ℂ f.symm K := by
    intro y hy
    rw [← he] at hy
    obtain ⟨x,hx,rfl⟩ := hy
    exact Uniformization.analytic_inverse ho hf (f.injOn.mono hw)
      (fun _ ht => f.left_inv (hw ht)) (hs hx)
  obtain ⟨g,G,I,r,hg,hr,_,hG,hI,e,_⟩ :=
    lemma_3_20 hh hk hn (hs.trans hw) he (hf.mono hs) hfi
  exact ⟨⟨g,hg,G,I,hG,hI⟩,r,hr,e⟩

/-- Analytic realization retaining the original conjugates on the outer half. -/
def Continues (p : CirclePair) (f h : OpenPartialHomeomorph ℂ ℂ)
    (J : ℂ → ℂ) (r : ℝ) : Prop :=
  CircleKAM.RingExtension p.map J r ∧ EqOn J (CircleKAM.exteriorMap f h) (annulus 1 r)

open CircleKAM

def reflection (p : CirclePair) (f h : OpenPartialHomeomorph ℂ ℂ) :=
  extendOuter (joinOuter (exteriorMap f h) p.direct)

theorem continues {p : CirclePair} {r : ℝ} (a : p.Represents f h)
    (b : OuterBranch (exteriorMap f h) r) : p.Continues f h (p.reflection f h) r := by
  refine ⟨ring_extension_of_join b ⟨p.front,a⟩, ?_⟩
  intro z hz
  rw [reflection,extend_outer_eq _ hz.1.le,joinOuter,ite_eq_left hz.1]

end CirclePair

end ANNS.ChapterIII.Dynamics.Perez
