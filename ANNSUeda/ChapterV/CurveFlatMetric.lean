module

public import ANNSUeda.ChapterV.MetricSigns

/-! # ANNS V.4.4. The flat metric from a holomorphic frame of the Ueda line. -/

@[expose] public section
open Set Filter Function
open scoped Topology Manifold ContDiff
namespace ANNS.ChapterV
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 185000
set_option maxRecDepth 4096
variable {X : Type} [TopologicalSpace X] {Z : Set X}
  {u v ψ φ r s : X → ℝ} {a b c : ℝ}

open ANNS.ChapterIV.SmoothCurve
open Ueda
variable [ChartedSpace (ℂ × ℂ) X] [IsManifold 𝓘(ℂ, ℂ × ℂ) ∞ X]
  {p : Z} {J : Type} {Ω : Set X} {A : System Z J Ω}

open DiscWeights
open ANNS.ChapterIII.Plurisubharmonic
local notation "E" => ℂ × ℂ
variable {D : Divisor E Z J}

variable [T2Space X]

theorem unit_logSq (h : interior Z = ∅) {U : Set X} (b : (A.ueda h).Frame U)
    {i j : J} {x : X} (hx : x ∈ (A.domain i ∩ A.domain j) ∩ U) :
    logSq (b.a i x) = logSq (b.a j x) + logSq ((A.divisorLine h).g i j x) := by
  rw [b.eqn _ _ _ hx,logSq_mul ((A.ueda h).ne i j x hx.1) (b.ne j x ⟨hx.1.2,hx.2⟩)]
  change logSq ((A.divisorLine h).g i j x / A.transition i j x) + _ = _
  simp only [logSq,norm_div,A.unit_norm _ _ _ hx.1,div_one]
  ring

/-- An explicit positively oriented potential convention: φᵢ = log |aᵢ|². -/
theorem flat_of_frame (h : interior Z = ∅) (hf : (A.ueda h).TrivialNear Z) :
    (curveDivisor A h).HasFlat := by
  obtain ⟨U,ho,hz,_,⟨b⟩⟩ := hf
  refine ⟨U,ho,hz,fun i y => logSq (b.a i y),⟨?_,?_⟩,?_⟩
  · intro i
    exact disc_weights_iff.mpr (psh_logSq ((A.isOpen i).inter ho) (b.hol i) (b.ne i)).1
  · intro i j x hx
    exact (congrArg (fun r : ℝ => (r : WithBot ℝ))
      (unit_logSq h b (i := i) (j := j) (x := x) ⟨⟨hx.1.1,hx.2.1⟩,hx.1.2⟩)).trans
      (WithBot.coe_add _ _)
  intro i
  exact flat_logSq ((A.isOpen i).inter ho) (b.hol i) (b.ne i)

end
end ANNS.ChapterV
