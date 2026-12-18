module

public import ANNS.ChapterIII.PshManifoldAgreement
public import ANNS.ChapterIII.LiftImmersion
public import ANNS.ChapterIII.AtlasEnvelope

/-! # ANNS III.2.88. Passing plurisubharmonic functions between an open subset and its open submanifold. -/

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

open Plurisubharmonic Metric

variable {u w : X → WithBot ℝ} {v : Y → WithBot ℝ} {d : Chart X} {r : X → ℝ}

open Plurisubharmonic.Strict AnalyticGeometry.Potentials

variable {l : ℕ∞ω}

theorem PshOn.congr (h : A.PshOn u U) (ho : IsOpen U) (he : EqOn u w U) :
    A.PshOn w U := fun _ hx ↦ (h _ hx).congr (he.eventuallyEq_of_mem (ho.mem_nhds hx))

theorem PshOn.mono (h : A.PshOn u U) (hi : V ⊆ U) : A.PshOn u V :=
  fun _ hy ↦ h _ (hi hy)

variable {W : Opens X}

def readOpen (W : Opens X) (v : W → WithBot ℝ) (y : X) : WithBot ℝ :=
  if hy : y ∈ W then v ⟨y,hy⟩ else ⊥

theorem readOpen_val (v : W → WithBot ℝ) (z : W) : readOpen W v z = v z :=
  dite_eq_left z.property

theorem psh_open_at (z : W) :
    (A.openAtlas W).PshAt (u ∘ Subtype.val) z ↔ A.PshAt u z.val := by
  constructor
  · intro hv
    let f (y : X) : W := if hy : y ∈ W then ⟨y,hy⟩ else z
    have he : Subtype.val ∘ f =ᶠ[𝓝 z.val] id := by
      filter_upwards [W.isOpen.mem_nhds z.property] with y hy
      have h : y ∈ W := hy
      simp [f,h]
    have hf := (to_open_iff (A := A) (B := A) (x := z.val) W f).mpr
      ((A.identity _).congr he.symm)
    have hz : f z.val = z := Subtype.ext he.eq_of_nhds
    have h' : (A.openAtlas W).PshAt (u ∘ Subtype.val) (f z.val) := hz.symm ▸ hv
    exact (h'.comp hf).congr (he.fun_comp u)
  exact fun hu ↦ hu.comp ((A.open_embedding W).immersion.regular z)

theorem psh_open (A : Atlas X) (W : Opens X) (u : X → WithBot ℝ) :
    (A.openAtlas W).PshOn (u ∘ Subtype.val) univ ↔ A.PshOn u W :=
  ⟨fun h x hx ↦ (psh_open_at ⟨x,hx⟩).mp (h _ trivial),
    fun h z _ ↦ (psh_open_at z).mpr (h _ z.property)⟩

theorem read_psh (A : Atlas X) (W : Opens X) (v : W → WithBot ℝ) :
    (A.openAtlas W).PshOn v univ ↔ A.PshOn (readOpen W v) W := by
  rw [← psh_open]
  exact iff_of_eq (congrArg (fun u ↦ (A.openAtlas W).PshOn u univ)
    (funext (readOpen_val v)).symm)

end Atlas

end ANNS.ChapterIII.ComplexGeometry
