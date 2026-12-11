/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.WeilTheory.SmoothHypersurfaces.Cohomology.FermatCompactRecursion
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierGenericCoinvariantFibreSplit
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.GeometricLAdicUpperVanishing

/-! Middle concentration of separated polynomial phases over a finite
field with residue-field coefficients. Each degree tested here is that
of the compact direct image along the original structure morphism. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Polynomial
open Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.PhasePair
open ArtinSchreierTwist.SchemeMonodromy
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  hasSheafify_etaleModules_fourierKernel
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (k : Type) [Field k] [Fintype k]
local notation "A" m:arg => MvPolynomial (Fin m) k
local notation "f" m:arg => Spec.algebraMap k (A m)

def separatedPolynomial {m : ℕ} (P : Fin m → k[X]) : A m :=
  ∑ a, aeval (MvPolynomial.X a) (P a)

omit [Fintype k] in
theorem separatedPolynomial_succ (m : ℕ) (P : Fin (m+1) → k[X]) :
    separatedPolynomial k P = firstCoordinate k m (P 0) +
      tailCoordinates k m (separatedPolynomial k (fun a ↦ P a.succ)) := by
  rw [separatedPolynomial, Fin.sum_univ_succ]
  simp only [firstCoordinate, tailCoordinates, separatedPolynomial, map_sum, MvPolynomial.rename_polynomial_aeval_X]

variable (ℓ n : ℕ) [Fact ℓ.Prime] (ψ : AddChar k (ZMod (ℓ^(n+1)))) (B : BigEtaleSite.{0})
local notation "R" => ZMod (ℓ^(n+1))
local notation "site" m:arg => schemeSizeBelow_spec_mvPolynomial k B (Fin m)
local notation "K" => AlgebraicClosure k
local notation "L" m:arg x:arg t:arg => phaseLevelSheaf (R) ψ B (site m) x t
variable (j : CompactificationOf (Over.mk (affineLineStructureMap k))) (nt : ψ ≠ 1) (aux : ℓ ≠ ringChar k)

include nt aux j in
/-- Iterated Künneth with arbitrary prime-power coefficients, provided the
individual line groups are locally free over the arithmetic point. -/
theorem separatedCompactMiddle_of_free (m : ℕ) (P : Fin m → k[X])
    (degree : ∀ a, 0 < (P a).natDegree ∧ ¬ringChar k ∣ (P a).natDegree)
    (free : ∀ a, IsLocallyFreeEtaleModule (R) (arithmeticLineCohomology k (R) ψ B j (P a) 1))
    (x : GeometricPoint (Spec (.of (A m)))) (ja : CompactificationOf (Over.mk (f m))) (i : ℤ) (off : i ≠ m) :
    IsZero (relativeCompactCohomology (R) (f m) ja (L m x (separatedPolynomial k P)) i) := by
  induction m generalizing i with
  | zero =>
    have : LocallyOfFiniteType (f 0) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    by_cases neg : i < 0
    · let C := (DerivedCategory.Plus.singleFunctor _ 0).obj (L 0 x (separatedPolynomial k P))
      have := isGE_derivedLowerShriek_obj (R) (f 0) ja C 0
      exact DerivedCategory.Plus.isZero_homology_of_isGE _ 0 i neg
    · have dim : topologicalKrullDim (Spec (.of (A 0))) ≤ 0 := by
        rw [show topologicalKrullDim (Spec (.of (A 0))) = ringKrullDim (A 0) from
          PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _,
          MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
        simp
      exact arithmeticCompactZero_of_geometric (R) (f 0) ja (K) _ i (ModuleCat.subsingleton_of_isZero
        (isZero_compactSupportFrobeniusCohomologyGroup_single_of_topologicalKrullDim_le
          (f 0) ja (K) (ℓ^(n+1)) _ 0 (by simpa using dim) i (by omega)))
  | succ m ih =>
    have : LocallyOfFiniteType (f m) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    let jg : CompactificationOf (Over.mk (f m)) := IsCofiltered.nonempty.some
    let y := x.map (coordinateSpec k (tailCoordinates k m))
    let tailP := fun a : Fin m ↦ P a.succ
    have h := ih tailP (fun a ↦ degree a.succ) (fun a ↦ free a.succ) y jg (i-1) (by omega)
    have := (additive_preservesFiniteLimits_preservesFiniteColimits_tensorRight_of_isLocallyConstantWith _ (free 0)).1
    have shifted := separatedCompactTensorStep k ℓ n ψ B j (P 0) (degree 0).1 (degree 0).2 nt aux
      m x (separatedPolynomial k tailP) jg ja (i-1) (free 0)
    rw [separatedPolynomial_succ]
    simpa only [sub_add_cancel] using ((tensorRight _).map_isZero h).of_iso shifted

/-- Finite-type locally constant sheaves over a coefficient field are locally free. -/
theorem lineCompactFree_of_prime [Fact (ℓ^(n+1)).Prime] (P : k[X]) :
    IsLocallyFreeEtaleModule (R) (arithmeticLineCohomology k (R) ψ B j P 1) := by
  apply isLocallyConstantWith_of_imp (R) (fun E h ↦ ⟨inferInstance, (ModuleCat.isFG_iff E).1 h⟩)
  apply lineCompactLocallyConstant
  exact isConstructibleEtaleModule_of_isLocallyFreeEtaleModule (R)
    (isLocallyFreeEtaleModule_artinSchreierLevelSheaf k _ P (R) ψ B _ _ _)

include nt aux j in
theorem separatedCompactMiddle_of_prime [Fact (ℓ^(n+1)).Prime] (m : ℕ) (P : Fin m → k[X])
    (degree : ∀ a, 0 < (P a).natDegree ∧ ¬ringChar k ∣ (P a).natDegree)
    (x : GeometricPoint (Spec (.of (A m)))) (ja : CompactificationOf (Over.mk (f m))) (i : ℤ) (off : i ≠ m) :
    IsZero (relativeCompactCohomology (R) (f m) ja (L m x (separatedPolynomial k P)) i) :=
  separatedCompactMiddle_of_free k ℓ n ψ B j nt aux m P degree (fun a ↦ lineCompactFree_of_prime k ℓ n ψ B j (P a)) x ja i off

/-- At the bottom precision the vanishing holds for the actual geometric
groups, for arbitrary unary summands with tame positive degrees. -/
theorem separatedPhase_residueCohomology (ψ₀ : AddChar k (ZMod (ℓ^(0+1)))) (nt₀ : ψ₀ ≠ 1)
    (aux₀ : ℓ ≠ ringChar k) (m : ℕ) (P : Fin m → k[X])
    (degree : ∀ a, 0 < (P a).natDegree ∧ ¬ringChar k ∣ (P a).natDegree)
    (x : GeometricPoint (Spec (.of (A m)))) (ja : CompactificationOf (Over.mk (f m))) (i : ℤ) (off : i ≠ m) :
    IsZero ((compactSupportSheafCohomology (ZMod (ℓ^(0+1))) (f m) ja (K) i).obj
      (phaseLevelSheaf (ZMod (ℓ^(0+1))) ψ₀ B (site m) x (separatedPolynomial k P))) := by
  have : LocallyOfFiniteType (f m) := HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
  have : Fact (ℓ^(0+1)).Prime := ⟨by simpa using (Fact.out : ℓ.Prime)⟩
  let jl : CompactificationOf (Over.mk (affineLineStructureMap k)) := IsCofiltered.nonempty.some
  have zero := separatedCompactMiddle_of_prime k ℓ 0 ψ₀ B jl nt₀ aux₀ m P degree x ja i off
  let g := Stacks.Frobenius.specAlgebraMap k (K)
  have hz := (etaleModuleGlobalSections.{0,0} (ZMod (ℓ^(0+1))) (Spec (.of (K)))).map_isZero
    ((etaleModuleInverseImage.{0,0} (ZMod (ℓ^(0+1))) g).map_isZero zero)
  exact hz.of_iso (arithmeticCompactFibreIso _ (f m) ja (K) _ i).symm

end DimensionGrowth.PhasePair
