/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.PhaseFamilies.WeilPhaseSumMonodromy
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ArtinSchreierLevelSheafBasePoint
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.AffineLineFourierKernel

/-! The finite-level coefficient identity in Deligne (8.10), with arbitrary
one-variable summands, on the original small étale site. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory MonoidalCategory Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
open DimensionGrowth.ArtinSchreierTwist.SchemeMonodromy
namespace DimensionGrowth.PhasePair
attribute [local instance] Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Fintype k] {A : Type} [CommRing A] [Algebra k A]
  [ConnectedSpace (Spec (.of A))] (Λ : Type) [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
  (B : BigEtaleSite.{0}) (hA : B.Contains (Spec (.of A))) (x : GeometricPoint (Spec (.of A)))

local instance phaseSheafify (S : Scheme.{0}) : HasSheafify S.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale S Λ

abbrev phaseLevelSheaf (r : A) :=
  artinSchreierLevelSheaf k A r Λ ψ B hA x (fibreLift (k := k) r x)

variable {Λ} in
/-- Ordered tensor with value the tensor unit on an empty family. -/
def finiteSheafTensor {S : Scheme.{0}} : (m : ℕ) → (Fin m → EtaleModules.{0,0} Λ S) → EtaleModules.{0,0} Λ S
  | 0, _ => 𝟙_ _
  | m+1, F => F 0 ⊗ finiteSheafTensor m (fun i ↦ F i.succ)

local notation "L" r:arg => phaseLevelSheaf Λ ψ B hA x r

theorem phaseLevelSheaf_pullback {R : Type} [CommRing R] [Algebra k R] [ConnectedSpace (Spec (.of R))]
    (hR : B.Contains (Spec (.of R))) (y : GeometricPoint (Spec (.of R))) (φ : R →ₐ[k] A) (r : R) :
    Nonempty ((etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom φ.toRingHom))).obj
        (phaseLevelSheaf Λ ψ B hR y r) ≅ L (φ r)) :=
  nonempty_etaleModuleInverseImage_artinSchreierLevelSheaf_iso_of_basePoint R Λ ψ B hR φ hA
    (fibreLift (k := k) r y) x (fibreLift (k := k) (φ r) x)

/-- Specified sheaves of individual terms tensor to the sheaf of the
sum. This also identifies the constant coefficient when m=0. -/
theorem phaseLevelSheaf_sum (m : ℕ) (v : Fin m → A) (F : Fin m → EtaleModules.{0,0} Λ (Spec (.of A)))
    (term : ∀ i, Nonempty (F i ≅ L (v i))) :
    Nonempty (finiteSheafTensor m F ≅ L (∑ i, v i)) := by
  induction m with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    obtain ⟨e⟩ := nonempty_artinSchreierLevelSheaf_iso_constantSheaf_of_sub_eq k A 0 Λ ψ B hA 0
      (by simp [Fintype.card_ne_zero]) x (fibreLift (k := k) 0 x)
    exact ⟨etaleModuleTensorUnitIso Λ _ ≪≫ e.symm⟩
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    obtain ⟨e⟩ := ih (fun i ↦ v i.succ) (fun i ↦ F i.succ) (fun i ↦ term i.succ)
    exact ⟨((term 0).some ⊗ᵢ e) ≪≫ artinSchreierLevelSheafTensorIso k A _ _ Λ ψ B hA x _ _ _⟩

/-- On any connected affine base, phase polynomials in m functions are
the tensor product of the pullbacks from their original affine lines. -/
theorem separatedPhaseLevelSheaf (m : ℕ) (u : Fin m → A) (P : Fin m → k[X])
    (y : GeometricPoint (Spec (.of k[X]))) :
    Nonempty (finiteSheafTensor m (fun i ↦
      (etaleModuleInverseImage.{0,0} Λ (Spec.map (CommRingCat.ofHom (aeval (u i)).toRingHom))).obj
        (phaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_polynomial k B) y (P i))) ≅
      L (∑ i, aeval (u i) (P i))) :=
  phaseLevelSheaf_sum Λ ψ B hA x _ _ _ fun i ↦
    phaseLevelSheaf_pullback Λ ψ B hA x _ y (aeval (u i)) (P i)

/-- The Fermat phase on affine m-space, over the finite field itself. -/
theorem fermatLevelSheaf (k : Type) [Field k] [Fintype k] (Λ : Type) [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0}) (m d : ℕ)
    (x : GeometricPoint (Spec (.of (MvPolynomial (Fin m) k)))) :
    let h := schemeSizeBelow_spec_mvPolynomial k B (Fin m)
    let U := phaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_polynomial k B) (affineLineOrigin k) ((X:k[X])^d)
    Nonempty (finiteSheafTensor m (fun i ↦ (etaleModuleInverseImage.{0,0} Λ (Spec.map
        (CommRingCat.ofHom (aeval (MvPolynomial.X i : MvPolynomial (Fin m) k)).toRingHom))).obj U) ≅
      phaseLevelSheaf Λ ψ B h x (∑ i : Fin m, MvPolynomial.X i ^ d)) := by
  simpa only [map_pow,aeval_X] using
    separatedPhaseLevelSheaf Λ ψ B (schemeSizeBelow_spec_mvPolynomial k B (Fin m)) x m
      MvPolynomial.X (fun _ ↦ (X:k[X])^d) (affineLineOrigin k)

end DimensionGrowth.PhasePair
