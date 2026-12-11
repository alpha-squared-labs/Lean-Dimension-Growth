/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatProjectionLisse

/-! Arithmetic fibres retain the value of the remaining phase.
Over a separably closed point this coefficient is the tensor unit. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.PhasePair
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard hasSheafify_etaleModules_fourierKernel etaleModuleInverseImageSheafPullbackMonoidal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ]
  (ψ : AddChar k Λ) (B : BigEtaleSite.{0}) (m : ℕ)
variable (x : GeometricPoint (Spec (.of (MvPolynomial (Fin (m+1)) k))))
  (j : CompactificationOf (Over.mk (affineLineStructureMap k))) (P : k[X]) (Q : MvPolynomial (Fin m) k) (i : ℤ)

abbrev separatedCoordinateCohomology := relativeCompactCohomology Λ (coordinateSpec k (tailCoordinates k m)) (j.baseChange (affineCoordinateSquare k m))
  (phaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin (m+1))) x (firstCoordinate k m P + tailCoordinates k m Q)) i

abbrev arithmeticLineCohomology := relativeCompactCohomology Λ (affineLineStructureMap k) j
  (phaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_polynomial k B) (affineLineOrigin k) P) i

variable {E : Type} [Field E] [Algebra k E] (hE : B.Contains (Spec (.of E)))
  (φ : MvPolynomial (Fin m) k →ₐ[k] E)

/-- On any field-valued point the compact cohomology sheaf carries the
one-variable group with the character twist at the evaluated tail phase. -/
def coordinateCompactFibreIso (y : GeometricPoint (Spec (.of (MvPolynomial (Fin m) k))))
    (z : GeometricPoint (Spec (.of E))) :
    (etaleModuleInverseImage.{0,0} Λ (coordinateSpec k φ)).obj
        (separatedCoordinateCohomology k Λ ψ B m x j P Q i) ≅
      (etaleModuleInverseImage.{0,0} Λ (Spec.algebraMap k E)).obj
        (arithmeticLineCohomology k Λ ψ B j P i) ⊗ phaseLevelSheaf Λ ψ B hE z (φ Q) := by
  let w := coordinateSpec k φ
  let g := Spec.algebraMap k (MvPolynomial (Fin m) k)
  let line := arithmeticLineCohomology k Λ ψ B j P i
  have base : w ≫ g = Spec.algebraMap k E := by
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun a ↦ φ.commutes a))
  let e := ((etaleModuleInverseImageCompIso Λ w g).app line).symm ≪≫
    eqToIso (congrArg (fun t ↦ (etaleModuleInverseImage.{0,0} Λ t).obj line) base)
  let v := (phaseLevelSheaf_pullback Λ ψ B hE z (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) y φ Q).some
  exact (etaleModuleInverseImage.{0,0} Λ w).mapIso (separatedCoordinateCompactIso k m Λ ψ B x y j P Q i) ≪≫
    (Functor.Monoidal.μIso (etaleModuleInverseImage.{0,0} Λ w) _ _).symm ≪≫ (e ⊗ᵢ v)

/-- All geometric fibres have the same cohomology module. Choosing a
root of the Artin–Schreier equation trivializes the remaining character. -/
theorem coordinateCompactGeometricFibre [IsSepClosed E] (hE : B.Contains (Spec (.of E)))
    (y : GeometricPoint (Spec (.of (MvPolynomial (Fin m) k)))) :
    Nonempty ((etaleModuleInverseImage.{0,0} Λ (coordinateSpec k φ)).obj
        (separatedCoordinateCohomology k Λ ψ B m x j P Q i) ≅
      (etaleModuleInverseImage.{0,0} Λ (Spec.algebraMap k E)).obj (arithmeticLineCohomology k Λ ψ B j P i)) := by
  let z : GeometricPoint (Spec (.of E)) := GeometricPoint.ofPoint _ (IsLocalRing.closedPoint E)
  obtain ⟨u, hu⟩ := ArtinSchreierTwist.exists_root k E (φ Q)
  obtain ⟨e⟩ := nonempty_artinSchreierLevelSheaf_iso_constantSheaf_of_sub_eq k E (φ Q) Λ ψ B hE
    u hu z (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k := k) (φ Q) z)
  exact ⟨coordinateCompactFibreIso k Λ ψ B m x j P Q i hE φ y z ≪≫
    (Iso.refl _ ⊗ᵢ (e ≪≫ (etaleModuleTensorUnitIso Λ _).symm)) ≪≫ (ρ_ _)⟩

end DimensionGrowth.PhasePair
