module

public import Oka.NormalizeValues

/-! Topology of simultaneous weak limits, using evaluation only where the germ is weakly holomorphic. -/

@[expose] public section
noncomputable section
open Set Filter TopologicalSpace CategoryTheory Opposite Limits
open scoped Topology Manifold ContDiff Classical
namespace Oka.Grauert.Normalize
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
open Transfer Stein AnalyticSheaf Cartan
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {A : Functions X} {B : Functions Y}
variable {p x y : X} {U D : Opens X} {f g : X → ℂ}
variable {V W : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
variable [NormedAddCommGroup W] [NormedSpace ℂ W]
variable {Z : Set V} {T : Set W} {u : X → V} {v : V → X}
variable {I : Type} [Fintype I]
variable {z w : Branch A}

/-- The value of a germ is used only over points where that germ is weakly holomorphic. -/
def tube (A : Functions X) (f : X → ℂ) (D : Set ℂ) : Set (Branch A) :=
  {w | Weak A w.base f ∧ w.val f ∈ D}

def subbasis (A : Functions X) : Set (Set (Branch A)) :=
  {s | (∃ U : Set X, IsOpen U ∧ s = Branch.base ⁻¹' U) ∨
        ∃ (f : X → ℂ) (D : Set ℂ), IsOpen D ∧ s = tube A f D}

instance branchTopology : TopologicalSpace (Branch A) := generateFrom (subbasis A)

theorem open_tube {D : Set ℂ} (h : IsOpen D) : IsOpen (tube A f D) :=
  isOpen_generateFrom_of_mem (g := subbasis A) (Or.inr ⟨f,D,h,rfl⟩)

theorem continuous_base (A : Functions X) : Continuous (Branch.base (A := A)) :=
  continuous_def.mpr fun U h =>
    isOpen_generateFrom_of_mem (g := subbasis A) (Or.inl ⟨U,h,rfl⟩)

theorem continuous_val (h : Weak A w.base f) :
    ContinuousAt (fun z : Branch A => z.val f) w := by
  apply tendsto_nhds.mpr
  intro D hD hw
  filter_upwards [(open_tube hD).mem_nhds (show w ∈ tube A f D from ⟨h,hw⟩)] with z hz
  exact hz.2

theorem tends_to_branch {ι : Type*} {L : Filter ι} {b : ι → Branch A}
    (i : Tendsto (fun y => (b y).base) L (𝓝 w.base))
    (j : ∀ f, Weak A w.base f → Tendsto (fun y => (b y).val f) L (𝓝 (w.val f))) :
    Tendsto b L (𝓝 w) := by
  apply tendsto_nhds_generateFrom_iff.mpr
  rintro s (⟨U,hU,rfl⟩|⟨f,D,hD,rfl⟩) hw
  · exact i (hU.mem_nhds hw)
  exact (i.eventually hw.1.near).and ((j f hw.1).eventually (hD.eventually_mem hw.2))
end Oka.Grauert.Normalize
