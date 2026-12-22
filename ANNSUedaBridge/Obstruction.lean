module

public import ANNSUedaBridge.ExcludedRefinement
public import ANNS.ChapterIII.PoleObstruction

/-! # ANNS V.4.6. Intrinsic finite Ueda type supplies the obstruction on adapted windows. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff Classical
open ANNS.ChapterIV.SmoothCurve ANNS.ChapterIII ComplexGeometry ANNS.ChapterIII.ComplexTangent
namespace ANNS.ChapterV.Surface
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 5700
variable {X : Type} [TopologicalSpace X] [ChartedSpace (ℂ × ℂ) X]
    [IsManifold 𝓘(ℂ,ℂ × ℂ) ∞ X] {Z : Set X}
    {x : X} {z : Z} {J : Type} {Ω : Set X}
    {A : System Z J Ω} {m : ℕ}

local notation "E" => ℂ × ℂ
local notation "I₂" => 𝓘(ℂ,ℂ × ℂ)

open NormalJet UedaLevi

namespace Family

variable [T2Space X] (F : Family A)

theorem obstructed (h : ¬ HasOrder Z (m+1)) :
    Obstructed F.patches F.rho m := by
  rintro ⟨u,hr⟩
  exact F.excluded h ⟨u,hr.unit,hr.order⟩

end Family

/-- No jet model, admissible cover or obstruction hypothesis is supplied
by the caller. In particular, the value of m is the intrinsic finite type. -/
theorem finite_type_data [T2Space X] (hs : Smooth Z) (hf : FiniteType Z m) :
    ∃ (J : Type) (Ω : Set X) (A : System Z J Ω) (F : Family A),
      A.Order m ∧ F.patches.Unitary F.rho ∧ F.patches.Order F.rho m ∧
        Obstructed F.patches F.rho m := by
  obtain ⟨J,Ω,A,ha⟩ := hf.2.1
  obtain ⟨F⟩ := Family.exists_family hs A
  exact ⟨J,Ω,A,F,ha,F.flat,F.order ha,F.obstructed hf.2.2⟩

end
end ANNS.ChapterV.Surface
