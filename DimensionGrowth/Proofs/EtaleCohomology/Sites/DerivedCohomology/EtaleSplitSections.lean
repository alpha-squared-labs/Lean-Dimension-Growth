/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.AffineEtaleStalk
public import DimensionGrowth.Proofs.EtaleCohomology.LocalSystems.ArtinSchreier.ArtinSchreierLocalTrivialization

/-! Sections of a split finite algebra, evaluated over one étale cover.
They enumerate the actual geometric fibres at every point above that cover. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped Classical TensorProduct
namespace DimensionGrowth.AffineEtaleStalk

private theorem splitEvaluations {D Ω I : Type} [CommRing D] [Field Ω] [Algebra D Ω] [Fintype I] :
    Function.Bijective (fun i : I ↦ (Algebra.ofId D Ω).comp (Pi.evalAlgHom D (fun _ : I ↦ D) i)) := by
  constructor
  · intro i j eq
    by_contra h
    have e := DFunLike.congr_fun eq (Pi.single i (1:D))
    simp [Pi.single_apply, h, Ne.symm h] at e
  · intro h
    have sum : ∑ i : I, h (Pi.single i 1) = 1 := by
      rw [← map_sum]
      exact (congrArg h (Finset.univ_sum_single (1 : I → D))).trans h.map_one
    obtain ⟨i,hi⟩ : ∃ i : I, h (Pi.single i 1) ≠ 0 := by
      by_contra! all
      simp [all] at sum
    refine ⟨i, AlgHom.ext fun v ↦ ?_⟩
    apply mul_right_cancel₀ hi
    change algebraMap D Ω (v i) * h (Pi.single i 1) = h v * h (Pi.single i 1)
    rw [← h.commutes, ← map_mul, ← map_mul]
    apply congrArg h
    ext j
    by_cases eq : j = i
    · subst j
      simp
    · simp [eq]

variable {R B D I : Type} [CommRing R] [CommRing B] [Algebra R B] [CommRing D] [Algebra R D] [Fintype I]
  (s : D ⊗[R] B ≃ₐ[D] (I → D))

/-- The section of the finite chart corresponding to its i-th sheet on the cover. -/
def sheetSection (i : I) : B →ₐ[R] D :=
  (AlgHom.liftEquiv R D B D).symm ((Pi.evalAlgHom D _ i).comp s.toAlgHom)

theorem sheetSection_points {Ω : Type} [Field Ω] [Algebra D Ω] [Algebra R Ω] [IsScalarTower R D Ω] :
    Function.Bijective (fun i ↦ (IsScalarTower.toAlgHom R D Ω).comp (sheetSection s i)) := by
  let E := AlgHom.liftEquiv R D B Ω
  let J := AlgEquiv.arrowCongr s.symm (AlgEquiv.refl (R := D) (A₁ := Ω))
  have H := E.symm.bijective.comp (J.bijective.comp (splitEvaluations (D := D) (Ω := Ω) (I := I)))
  convert H using 1
  funext i
  apply AlgHom.ext
  intro b
  rfl

variable (etB : Algebra.Etale R B) (etD : Algebra.Etale R D)

/-- Above each point of the chosen cover, the same labelled scheme sections
are bijective onto the fibre of the finite étale site object. -/
theorem sheetSection_geometricPoints {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (p : Spec (.of Ω) ⟶ Spec (.of R))
    (x : (Scheme.pointSmallEtale p).fiber.obj (siteObject R D etD)) :
    Function.Bijective (fun i ↦ (Scheme.pointSmallEtale p).fiber.map (siteMap etB etD (sheetSection s i)) x) := by
  obtain ⟨f,rfl⟩ : ∃ f : R →+* Ω, Spec.map (CommRingCat.ofHom f) = p :=
    ⟨(Spec.preimage p).hom, Spec.map_preimage p⟩
  let y := geometricPointsEquiv R D etD f x
  let := f.toAlgebra
  let := y.val.toAlgebra
  let : IsScalarTower R D Ω := .of_algebraMap_eq' y.property.symm
  let E : (B →ₐ[R] Ω) ≃ {u : B →+* Ω // u.comp (algebraMap R B) = f} :=
    { toFun := fun a ↦ ⟨a.toRingHom, a.comp_algebraMap⟩
      invFun := fun a ↦ { __ := a.val, commutes' := DFunLike.congr_fun a.property }
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let Z := geometricPointsEquiv R B etB f
  have H := Z.symm.bijective.comp (E.bijective.comp (sheetSection_points (Ω := Ω) s))
  convert H using 1
  funext i
  apply Z.injective
  rw [Function.comp_apply, Z.apply_symm_apply]
  exact Subtype.ext (geometricPointsEquiv_map etB f etD (sheetSection s i) x)

end DimensionGrowth.AffineEtaleStalk
