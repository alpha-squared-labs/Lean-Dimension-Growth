/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.AlgebraicGeometry.ProjectiveGeometry.Projections.FiniteBirationalSections
import DimensionGrowth.Proofs.CubicHypersurfaces.PolarEstimates.Geometry.SectionPolarTests
import Mathlib.RingTheory.Nullstellensatz

/-! Finite birational lifting in the original polynomial coordinate rings.
The denominator can be chosen before the equations of the section. -/

public noncomputable section
open MvPolynomial
namespace DimensionGrowth

private theorem section_comap_radical {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (onto : Function.Surjective f) (J : Ideal A) :
    ((J.map f).radical).comap f = (RingHom.ker f ⊔ J).radical := by
  rw [Ideal.comap_radical,Ideal.comap_map_of_surjective _ onto,← RingHom.ker_eq_comap_bot,sup_comm]

private theorem section_prime_of_comap {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (onto : Function.Surjective f) (I : Ideal B) (prime : (I.comap f).IsPrime) : I.IsPrime := by
  let _ := prime
  rw [← Ideal.map_comap_of_surjective f onto I]
  exact Ideal.map_isPrime_of_surjective onto (Ideal.ker_le_comap f)

private theorem section_quotient_dim {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (onto : Function.Surjective f) (I : Ideal B) : ringKrullDim (A ⧸ I.comap f) = ringKrullDim (B ⧸ I) :=
  ringKrullDim_eq_of_ringEquiv (RingEquiv.ofBijective (Ideal.quotientMap I f le_rfl)
    ⟨Ideal.quotientMap_injective,Ideal.quotientMap_surjective onto⟩)

/-- For the chosen projection, a single denominator in the target polynomial
ring works for every future section. Both resulting radicals are in the
original ambient coordinates. -/
theorem finiteProjection_sectionRadical {k : Type} [Field k] {n m : ℕ}
    (I : Ideal (Poly k n)) [I.IsPrime] (π : Poly k m →ₐ[k] Poly k n)
    (finite : let ψ := (Ideal.Quotient.mkₐ k I).comp π
      Module.Finite ψ.range (Poly k n ⧸ I))
    (conductor : let ψ := (Ideal.Quotient.mkₐ k I).comp π
      ∃ b : ψ.range, b ≠ 0 ∧ ∀ x : Poly k n ⧸ I, b.val*x ∈ ψ.range) :
    let ψ := (Ideal.Quotient.mkₐ k I).comp π
    ∃ H : Poly k m, H ∉ RingHom.ker ψ.toRingHom ∧ ∀ {r d : ℕ} (f : Fin r → Poly k m),
      let J := (RingHom.ker ψ.toRingHom ⊔ Ideal.span (Set.range f)).radical
      J.IsPrime → ringKrullDim (Poly k m ⧸ J) = d → ((d+r : ℕ) : WithBot ℕ∞) ≤ ringKrullDim (Poly k n ⧸ I) →
      H ∉ J → (I ⊔ Ideal.span (Set.range fun j ↦ π (f j))).radical.IsPrime := by
  let q := Ideal.Quotient.mkₐ k I
  let ψ := q.comp π
  let φ := ψ.rangeRestrict.toRingHom
  have onto : Function.Surjective φ := ψ.rangeRestrict_surjective
  have ker : RingHom.ker φ = RingHom.ker ψ.toRingHom := Ideal.ext fun _ ↦ by
    change (ψ.rangeRestrict _ = 0) ↔ (ψ _ = 0)
    exact ⟨fun h ↦ congrArg Subtype.val h,fun h ↦ Subtype.ext h⟩
  let _ : Module.Finite ψ.range (Poly k n ⧸ I) := finite
  let _ : Algebra.IsIntegral ψ.range (Poly k n ⧸ I) := Algebra.IsIntegral.of_finite _ _
  let _ := (faithfulSMul_iff_algebraMap_injective ψ.range (Poly k n ⧸ I)).mpr
    (show Function.Injective (algebraMap ψ.range (Poly k n ⧸ I)) from Subtype.val_injective)
  obtain ⟨c,nc,den⟩ := conductor
  obtain ⟨H,rep⟩ := onto c
  refine ⟨H,fun h ↦ nc (rep ▸ Subtype.ext (show ψ H = 0 from h)),?_⟩
  intro r d f J prime dim expected outside
  let Z := Ideal.span (Set.range f)
  let T := Ideal.span (Set.range fun j ↦ φ (f j))
  have mapped : Z.map φ = T := by rw [Ideal.map_span,← Set.range_comp]; rfl
  have contracted : T.radical.comap φ = J := by
    rw [← mapped,section_comap_radical φ onto,ker]
  have subprime : T.radical.IsPrime := section_prime_of_comap φ onto _ (contracted.symm ▸ prime)
  have dimB := (section_quotient_dim φ onto T.radical).symm.trans (contracted.symm ▸ dim)
  have lift := finiteBirationalSection_prime_of_expectedDimension k (fun j ↦ φ (f j)) subprime dimB expected c
    (fun h ↦ outside (contracted ▸ (show φ H ∈ T.radical from rep ▸ h)))
    (fun x ↦ ⟨⟨_,den x⟩,rfl⟩)
  let V := Ideal.span (Set.range fun j ↦ π (f j))
  have upper : V.map q.toRingHom = Ideal.span (Set.range fun j ↦ algebraMap ψ.range (Poly k n ⧸ I) (φ (f j))) := by
    change (Ideal.span _).map _ = _
    rw [Ideal.map_span,←Set.range_comp]; rfl
  have vp : (V.map q.toRingHom).radical.IsPrime := upper.symm ▸ lift
  have pull := vp.comap q.toRingHom
  rw [section_comap_radical q.toRingHom Ideal.Quotient.mk_surjective,show RingHom.ker q.toRingHom = I from Ideal.mk_ker] at pull
  exact pull

end DimensionGrowth
