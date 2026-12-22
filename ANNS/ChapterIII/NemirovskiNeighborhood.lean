module

public import ANNS.ChapterIII.NemirovskiTheorem

/-! # ANNS III.2.191. A defining function need only be given on an open neighborhood. -/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2420000
set_option synthInstance.maxHeartbeats 220000

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical
namespace ANNS.ChapterIII.Nemirovski

set_option backward.defeqAttrib.useBackward true
set_option maxRecDepth 5500
open ComplexTangent ComplexGeometry Filter Set Function
open scoped Topology ContDiff Manifold ComplexOrder ComplexConjugate
open ANNS.ChapterII ANNS.ChapterII.Ringed
open ComplexGeometry.AnalyticGeometry Plurisubharmonic Plurisubharmonic.Strict
variable {X : Type} [TopologicalSpace X] {A : Atlas X} {x y : X} {n : ℕ}
variable {ψ f : X → ℝ} {U W : Opens X} {V M : Set X} {b : A.Pure n}

theorem regular_back (b : A.Pure n) (x : U)
    (d : (A.openAtlas U).RealCAt ∞ ((U : Set X).domRestrict ψ) x)
    (r : RegularPoint (A.openAtlas U) ((U : Set X).domRestrict ψ) x) :
    RegularPoint A ψ x.val := by
  let c := Atlas.open_pure b U
  have h : fderiv ℝ ((U : Set X).domRestrict ψ ∘ (c.coord x).symm) (c.coord x x) ≠ 0 :=
    r.chart d (c.admitted x) (c.mem x)
  rw [Serre.OnOpen.value b U,(restrict_near b U x ψ).fderiv_eq] at h
  exact ⟨_,b.admitted x.val,b.mem x.val,h⟩

theorem psh_back (b : A.Pure n) (x : U) {v : X → WithBot ℝ}
    (h : (A.openAtlas U).PshAt ((U : Set X).domRestrict v) x) :
    A.PshAt v x.val := by
  let c := Atlas.open_pure b U
  obtain ⟨D,ho,hx,hp⟩ := (Atlas.psh_iff (c.admitted x) (c.mem x)).mp h
  apply (Atlas.psh_iff (b.admitted x.val) (b.mem x.val)).mpr
  obtain ⟨S,e,k,w⟩ := _root_.mem_nhds_iff.mp (restrict_near b U x v)
  change c.coord x x ∈ D at hx
  rw [Serre.OnOpen.value b U] at hx
  exact ⟨D ∩ S,ho.inter k,⟨hx,w⟩,(hp.mono inter_subset_left).congr
    (ho.inter k) (fun _ hy => e hy.2)⟩

theorem on_neighborhood [T2Space X] [SecondCountableTopology X]
    (b : A.Pure 2) (s : SteinSpace (A.object.restrict U))
    (ne : (frontier (U : Set X)).Nonempty) (k : IsCompact (frontier (U : Set X)))
    (l : LeviLeaf.Flat A (frontier (U : Set X))) (i : frontier (U : Set X) ⊆ W) :
    ¬ ∃ ψ : W → ℝ, (A.openAtlas W).RealCOn ∞ ψ univ ∧
      (A.openAtlas W).PshOn (Plane.ofReal ψ) univ ∧
      (∀ x : W, x.val ∈ U ↔ ψ x < 0) ∧
      (∀ x : W, x.val ∈ frontier (U : Set X) ↔ ψ x = 0) ∧
      ∀ x : W, x.val ∈ frontier (U : Set X) → RegularPoint (A.openAtlas W) ψ x := by
  rintro ⟨ψ,h,p,d,z,r⟩
  let f : X → ℝ := fun x => if t : x ∈ W then ψ ⟨x,t⟩ else 0
  have e : (W : Set X).domRestrict f = ψ := funext fun x => dite_eq_left x.property
  rw [← e] at h p d z r
  exact theorem_2_191 b s ne k l ⟨W,f,W.isOpen,i,
    fun x hx => (real_open b (U:=W) ⟨x,hx⟩).mp (h _ trivial),
    fun x hx => psh_back b (U:=W) ⟨x,hx⟩ (p _ trivial),
    fun x hx => d ⟨x,hx⟩,fun x hx => z ⟨x,hx⟩,
    fun x hx => regular_back b (U:=W) ⟨x,i hx⟩ (h _ trivial) (r _ hx)⟩

end ANNS.ChapterIII.Nemirovski
