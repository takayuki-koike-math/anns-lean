module

public import ANNSUedaBridge.PerezInnerBoundary

/-! # The rotation calculation before taking the limit in (265)

For a closed subdisk with an analytic chart through its boundary, the
external circle dynamics are analytically conjugate to the inner rotation.
No smoothness of the boundary of the limiting Siegel disk is assumed.
-/

@[expose] public section
noncomputable section
open Filter Topology Set Metric
namespace ANNS.ChapterIII.Dynamics.Perez

variable {K : Set ℂ} {h φ f : OpenPartialHomeomorph ℂ ℂ}
  {G : ℂ → ℂ} {g : Circle ≃ₜ Circle} {r θ : ℝ}

/-- Compare the external trace in III.3.20 with the internal dynamics on
the same Jordan curve. The inner chart has been scaled to the unit disk. -/
theorem ExteriorHolomorphic.inner_conjugacy (hh : ExteriorHolomorphic K h)
    (hd : closedBall (0 : ℂ) 1 ⊆ φ.source) (he : φ '' closedBall (0 : ℂ) 1 = K)
    (ha : AnalyticOnNhd ℂ φ (closedBall (0 : ℂ) 1)) (hb : AnalyticOnNhd ℂ φ.symm K)
    (hs : K ⊆ f.source) (hi : f '' K = K)
    (hm : ∀ z : Circle, f (φ z) = φ ((Circle.exp (2 * Real.pi * θ) * z : Circle) : ℂ))
    (hG : Collar.Extends g G) (hr : 1 < r)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z))) :
    ∃ (η : Circle ≃ₜ Circle) (ho : PreservesUnitOrientation η),
      Collar.RealAnalytic η ho ∧
      ∀ z : Circle, g (η z) = η (Circle.exp (2 * Real.pi * θ) * z) := by
  obtain ⟨η,ho,W,s,hη,hw,hagree,hw',hcoord⟩ := hh.disk_boundary hd he ha hb
  have hin (z : Circle) : (z:ℂ) ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall,dist_zero_right,Circle.norm_coe]
  have hmem (y : Circle) : W y ∈ K := by
    obtain ⟨z,rfl⟩ := η.surjective y
    rw [hcoord,← he]
    exact ⟨z,hin z,rfl⟩
  have hk : IsCompact K := he ▸ (isCompact_closedBall _ _).image_of_continuousOn
    (φ.continuousOn.mono hd)
  have hn : K.Nonempty := ⟨_,hmem 1⟩
  have hact := hh.boundary_action hk hn hs hi hG hr hext hw hagree
    (fun y => (hw' y).continuousAt) hmem
  refine ⟨η,ho,hη,fun z => ?_⟩
  obtain ⟨w,hw₁⟩ := η.surjective (g (η z))
  have hval := hact (η z)
  rw [← hw₁,hcoord,hcoord,hm] at hval
  have hid : w = Circle.exp (2 * Real.pi * θ) * z :=
    Subtype.ext (φ.injOn (hd (hin w)) (hd (hin _)) hval)
  rw [← hw₁,hid]

/-- For every radius strictly inside the linearizing disk, the positive
external homeomorphism has rotation number θ modulo one. The analytic
hypotheses are stated on the source and target of the rescaled chart. -/
theorem ExteriorHolomorphic.inner_rotation (hh : ExteriorHolomorphic K h)
    (hd : closedBall (0 : ℂ) 1 ⊆ φ.source) (he : φ '' closedBall (0 : ℂ) 1 = K)
    (ha : AnalyticOnNhd ℂ φ φ.source) (hb : AnalyticOnNhd ℂ φ.symm φ.target)
    (hs : K ⊆ f.source) (hi : f '' K = K)
    (hm : ∀ z : Circle, f (φ z) = φ ((Circle.exp (2 * Real.pi * θ) * z : Circle) : ℂ))
    (hG : Collar.Extends g G) (hr : 1 < r)
    (hext : ∀ z : ℂ, 1 < ‖z‖ → ‖z‖ < r → G z = h.symm (f (h z)))
    (hg : PreservesUnitOrientation g) :
    unitRotationNumber hg = (θ : AddCircle (1 : ℝ)) := by
  have ht : K ⊆ φ.target := by
    rw [← he]
    rintro _ ⟨z,hz,rfl⟩
    exact φ.map_source (hd hz)
  obtain ⟨η,ho,_,hη⟩ := hh.inner_conjugacy hd he (ha.mono hd) (hb.mono ht)
    hs hi hm hG hr hext
  obtain ⟨R,p,hR,hθ⟩ := lemma_3_2_unit_rigid θ
  refine (lemma_3_2_unit_conjugacy p hg ho ?_).trans hθ
  intro z
  rw [hR,hη]

end ANNS.ChapterIII.Dynamics.Perez
