/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.ExponentialSums.PolynomialPhases.FermatPhaseLevelSheaf
public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseRelativeKunneth

/-! Compact integration of one coordinate of the Fermat phase. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial MonoidalCategory
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.PhasePair
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
  HasDerivedCategory.standard hasSheafify_etaleModules_fourierKernel
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] (m : ℕ)
local notation "A" n:arg => MvPolynomial (Fin n) k

abbrev firstCoordinate : k[X] →ₐ[k] A (m+1) := aeval (MvPolynomial.X 0)
abbrev tailCoordinates : A m →ₐ[k] A (m+1) := MvPolynomial.rename Fin.succ
abbrev coordinateSpec {R T : Type} [CommRing R] [CommRing T] [Algebra k R] [Algebra k T]
    (φ : R →ₐ[k] T) := Spec.map (CommRingCat.ofHom φ.toRingHom)
local notation "T₀" => coordinateSpec k (firstCoordinate k m)
local notation "π" => coordinateSpec k (tailCoordinates k m)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap k (A m)))

/-- The scheme square cutting off the first coordinate of affine space is
cartesian, also in relative dimension zero on the base. -/
theorem affineCoordinateSquare : IsPullback T₀ π (affineLineStructureMap k) g := by
  apply isPullback_SpecMap_of_isPushout
  refine { w := ?_, isColimit' := ?_ }
  · apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    exact ((firstCoordinate k m).commutes a).trans ((tailCoordinates k m).commutes a).symm
  · refine ⟨PushoutCocone.isColimitAux' _ fun s ↦ ?_⟩
    let c := s.inl.hom.comp (algebraMap k k[X])
    let u : Fin (m+1) → s.pt := Fin.cases (s.inl.hom X) (fun i ↦ s.inr.hom (MvPolynomial.X i))
    let e := MvPolynomial.eval₂Hom c u
    refine ⟨CommRingCat.ofHom e, ?_, ?_, ?_⟩
    · apply CommRingCat.hom_ext
      apply Polynomial.ringHom_ext
      · intro a
        change e (aeval _ (C a)) = _
        simp [e, c]
      · change e (aeval _ X) = _
        simp [e, u]
    · apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        change e (MvPolynomial.rename Fin.succ (MvPolynomial.C a)) = _
        rw [MvPolynomial.rename_C, MvPolynomial.eval₂Hom_C]
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom s.condition) a
      · intro i
        change e (MvPolynomial.rename Fin.succ (MvPolynomial.X i)) = _
        simp [e, u]
    · intro h hL hR
      apply CommRingCat.hom_ext
      apply MvPolynomial.ringHom_ext
      · intro a
        have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hL) (C a)
        change h.hom (firstCoordinate k m (C a)) = _ at h'
        simpa [firstCoordinate, e, c] using h'
      · intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hL) (X : k[X])
          change h.hom (firstCoordinate k m X) = _ at h'
          simpa [firstCoordinate, e, u] using h'
        · have h' := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hR) (MvPolynomial.X j)
          change h.hom (MvPolynomial.rename Fin.succ (MvPolynomial.X j)) = _ at h'
          simpa [firstCoordinate, e, u] using h'

variable [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
local notation "h₁" => schemeSizeBelow_spec_polynomial k B
local notation "hA" n:arg => schemeSizeBelow_spec_mvPolynomial k B (Fin n)
local notation "L₁" P:arg => phaseLevelSheaf Λ ψ B h₁ (affineLineOrigin k) P

/-- Exterior coefficient on the explicit affine coordinate square. -/
def separatedCoordinateSheafIso (x : GeometricPoint (Spec (.of (A (m+1)))))
    (y : GeometricPoint (Spec (.of (A m)))) (P : k[X]) (Q : A m) :
    (etaleModuleInverseImage.{0,0} Λ T₀).obj (L₁ P) ⊗
        (etaleModuleInverseImage.{0,0} Λ π).obj (phaseLevelSheaf Λ ψ B (hA m) y Q) ≅
      phaseLevelSheaf Λ ψ B (hA (m+1)) x (firstCoordinate k m P + tailCoordinates k m Q) := by
  let eL := (phaseLevelSheaf_pullback Λ ψ B (hA (m+1)) x h₁ (affineLineOrigin k)
    (firstCoordinate k m) P).some
  let eR := (phaseLevelSheaf_pullback Λ ψ B (hA (m+1)) x (hA m) y (tailCoordinates k m) Q).some
  exact (eL ⊗ᵢ eR) ≪≫ artinSchreierLevelSheafTensorIso k (A (m+1)) _ _ Λ ψ B (hA (m+1)) x _ _
    (ArtinSchreierTwist.SchemeMonodromy.fibreLift (k := k) _ x)

/-- Compact cohomology sheaves of a separated phase under the coordinate
projection, over the original finite field and with arbitrary finite coefficients. -/
def separatedCoordinateCompactIso (x : GeometricPoint (Spec (.of (A (m+1)))))
    (y : GeometricPoint (Spec (.of (A m)))) (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (P : k[X]) (Q : A m) (i : ℤ) :
    relativeCompactCohomology Λ π (j.baseChange (affineCoordinateSquare k m))
        (phaseLevelSheaf Λ ψ B (hA (m+1)) x (firstCoordinate k m P + tailCoordinates k m Q)) i ≅
      (etaleModuleInverseImage.{0,0} Λ g).obj
        (relativeCompactCohomology Λ (affineLineStructureMap k) j (L₁ P) i) ⊗ phaseLevelSheaf Λ ψ B (hA m) y Q := by
  let e := separatedCoordinateSheafIso k m Λ ψ B x y P Q
  let D := DerivedCategory.Plus.singleFunctor (EtaleModules.{0,0} Λ (Spec (.of (A (m+1))))) 0
  let R := derivedLowerShriek.{0,0} π (j.baseChange (affineCoordinateSquare k m)) Λ
  have : LocallyOfFiniteType (affineLineStructureMap k) := locallyOfFiniteType_specPolynomial k
  exact (DerivedCategory.Plus.homologyFunctor _ i).mapIso (R.mapIso (D.mapIso e.symm)) ≪≫
    relativeCompactExteriorIso Λ j (affineCoordinateSquare k m) _ _
      (isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ Q Λ ψ B (hA m) y _) i

/-- Removing the first Fermat variable contributes precisely the one-variable
compact cohomology sheaf at every degree. -/
theorem fermatCoordinateCompactIso (x : GeometricPoint (Spec (.of (A (m+1)))))
    (y : GeometricPoint (Spec (.of (A m)))) (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (d : ℕ) (i : ℤ) :
    Nonempty (relativeCompactCohomology Λ π (j.baseChange (affineCoordinateSquare k m))
        (phaseLevelSheaf Λ ψ B (hA (m+1)) x (∑ a : Fin (m+1), MvPolynomial.X a ^ d)) i ≅
      (etaleModuleInverseImage.{0,0} Λ g).obj
        (relativeCompactCohomology Λ (affineLineStructureMap k) j (L₁ ((X:k[X])^d)) i) ⊗
      phaseLevelSheaf Λ ψ B (hA m) y (∑ a : Fin m, MvPolynomial.X a ^ d)) := by
  rw [Fin.sum_univ_succ]
  simpa only [firstCoordinate, tailCoordinates, map_pow, aeval_X, map_sum, MvPolynomial.rename_X]
    using Nonempty.intro (separatedCoordinateCompactIso k m Λ ψ B x y j ((X:k[X])^d)
      (∑ a : Fin m, MvPolynomial.X a ^ d) i)

end DimensionGrowth.PhasePair
