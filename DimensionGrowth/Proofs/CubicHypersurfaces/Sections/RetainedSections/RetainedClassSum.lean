/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.CubicHypersurfaces.PointCounts.Surfaces.SurfaceResidueClasses
import DimensionGrowth.Proofs.CubicHypersurfaces.Sections.PlaneSections.PlaneHeightSum
import DimensionGrowth.Proofs.CubicHypersurfaces.Singularities.SingularOrConicalSections

/-! Sum over actual residue fibres independently at each prime. -/

@[expose] public noncomputable section
open NumberField MvPolynomial
open scoped Classical
namespace DimensionGrowth

/-- The fibre is in the original integral box and includes the gradient
retention test. Empty fibres contribute zero. -/
def retainedClassPoints {K k : Type} [Field K] [NumberField K] [Field k] (red : 𝓞 K →+* k)
    (f : Poly (𝓞 K) 3) (B Y : ℝ) (r : Vec k 3) : Set (Vec (𝓞 K) 3) :=
  {a | ((eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B) ∧ retainedTangentAt (RingHom.ker red) f a Y) ∧ red ∘ a = r}

/-- Sum after a common set of original points (for instance points on
repeated lines) has already been handled for the whole prime. -/
theorem retainedClasses_countOn {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : 𝓞 K →+* k) (f : Poly (𝓞 K) 3) (B Y : ℝ) (S : Set (Vec (𝓞 K) 3))
    {D O E : ℝ} (hO : 0 ≤ O) (hE : 0 ≤ E) :
    let h := map red f
    h.totalDegree = 3 → CardBound (surfaceLines (geometric (affineCubicClosure h 1 0))) D →
    (∀ r : Vec k 3, (retainedClassPoints red f B Y r).Nonempty → ordinaryCubicResidue h r →
      CardBound (retainedClassPoints red f B Y r ∩ S) O) →
    (∀ r : Vec k 3, (retainedClassPoints red f B Y r).Nonempty → ¬ordinaryCubicResidue h r →
      CardBound (retainedClassPoints red f B Y r ∩ S) E) →
    CardBound ({a : Vec (𝓞 K) 3 | (eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B) ∧
      retainedTangentAt (RingHom.ker red) f a Y} ∩ S) (9*(Fintype.card k:ℝ)^2*O+D*(Fintype.card k)*E) := by
  intro h degree lines ordinary exceptional
  let Z := {a : Vec (𝓞 K) 3 | (eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B) ∧
    retainedTangentAt (RingHom.ker red) f a Y}
  let fibre := retainedClassPoints red f B Y
  let ord := {r : Vec k 3 | (fibre r).Nonempty ∧ ordinaryCubicResidue h r}
  let exc := {r : Vec k 3 | (fibre r).Nonempty ∧ ¬ordinaryCubicResidue h r}
  have first : CardBound ord (9*(Fintype.card k:ℝ)^2) := by
    apply (cubicSurface_residues h degree).subset
    rintro r ⟨⟨a,ha⟩,_⟩
    change eval r (map red f) = 0
    rw [← ha.2,← MvPolynomial.map_eval,ha.1.1.1,map_zero]
  have last : CardBound exc (D*Fintype.card k) := by
    apply (exceptionalCubic_residues h degree lines).subset
    intro r hr
    obtain ⟨v,nv,on⟩ := (show ∃ v, ∃ _ : v ≠ 0, ∀ t : Alg k,
      eval (t • v+algebraMap k (Alg k) ∘ r) (geometric h) = 0 from by
      simpa only [ordinaryCubicResidue,not_forall,Classical.not_imp,not_exists,not_not] using hr.2)
    exact ⟨v,nv,on⟩
  have good := cardBound_of_set_cover first (⋃ r : ord, fibre r.val ∩ S) (fun r ↦ fibre r.val ∩ S)
    (fun _ ha ↦ Set.mem_iUnion.mp ha) hO (fun r ↦ ordinary r.val r.property.1 r.property.2)
  have bad := cardBound_of_set_cover last (⋃ r : exc, fibre r.val ∩ S) (fun r ↦ fibre r.val ∩ S)
    (fun _ ha ↦ Set.mem_iUnion.mp ha) hE (fun r ↦ exceptional r.val r.property.1 r.property.2)
  apply (good.union bad).subset
  intro a ha
  let r := red ∘ a
  have mem : a ∈ fibre r := ⟨ha.1,rfl⟩
  by_cases o : ordinaryCubicResidue h r
  · exact Or.inl (Set.mem_iUnion.mpr ⟨⟨r,⟨a,mem⟩,o⟩,mem,ha.2⟩)
  · exact Or.inr (Set.mem_iUnion.mpr ⟨⟨r,⟨a,mem⟩,o⟩,mem,ha.2⟩)

theorem retainedClasses_count {K k : Type} [Field K] [NumberField K] [Field k] [Fintype k]
    (red : 𝓞 K →+* k) (f : Poly (𝓞 K) 3) (B Y : ℝ) {D O E : ℝ} (hO : 0 ≤ O) (hE : 0 ≤ E) :
    let h := map red f
    h.totalDegree = 3 → CardBound (surfaceLines (geometric (affineCubicClosure h 1 0))) D →
    (∀ r : Vec k 3, (retainedClassPoints red f B Y r).Nonempty → ordinaryCubicResidue h r →
      CardBound (retainedClassPoints red f B Y r) O) →
    (∀ r : Vec k 3, (retainedClassPoints red f B Y r).Nonempty → ¬ordinaryCubicResidue h r →
      CardBound (retainedClassPoints red f B Y r) E) →
    CardBound {a : Vec (𝓞 K) 3 | (eval a f = 0 ∧ ∀ i, integralWidth (a i:K) B) ∧
      retainedTangentAt (RingHom.ker red) f a Y} (9*(Fintype.card k:ℝ)^2*O+D*(Fintype.card k)*E) := by
  simpa only [Set.inter_univ] using retainedClasses_countOn red f B Y Set.univ (D := D) hO hE

end DimensionGrowth
