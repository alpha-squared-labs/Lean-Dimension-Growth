/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzCyclicOrderComparison
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.InducedCompactification
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformAmplitude
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! A quotient on the original arithmetic parameter line suffices to pass
top compact vanishing to the actual proper row of the geometric pencil. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz.ProjectivePencil
open EtaleCompactSections EtaleSpecialization EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier MvPolynomial
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize Sheaf.monoidalCategory
  isMonoidal_W_etaleModules Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
set_option maxHeartbeats 800000
set_option maxRecDepth 8000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "Yg" => Spec (.of (Polynomial K))
local notation "g₀" => Spec.algebraMap K (Polynomial K)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor _ n

section Quotient
/-- For a finite coefficient ring on the geometric affine line, top compact
vanishing after an exact tensor passes to quotient coefficients. -/
theorem compactTwo_zero_of_quotient {R : Type} [CommRing R] [Finite R]
    (J : CompactificationOf (Over.mk (g₀))) (N : EtaleModules.{0,0} R (Yg))
    (free : IsExactTensorRight R N) {V W : EtaleModules.{0,0} R (Yg)} (a : V ⟶ W) [Epi a]
    (zero : IsZero ((H 2).obj ((derivedLowerShriek.{0,0} (g₀) J R).obj ((sg).obj (V ⊗ N))))) :
    IsZero ((H 2).obj ((derivedLowerShriek.{0,0} (g₀) J R).obj ((sg).obj (W ⊗ N)))) := by
  let C := ShortComplex.mk (kernel.ι a) a (kernel.condition a)
  have ex : C.ShortExact := { exact := C.exact_of_f_is_kernel (kernelIsKernel a)
                              mono_f := inferInstanceAs (Mono (kernel.ι a))
                              epi_g := inferInstanceAs (Epi a) }
  have := free.1
  have := free.2.1
  have := free.2.2
  let T := Stacks.Cohomology.BaseChange.singleTrianglePlus (ex.map_of_exact (tensorRight N))
  have dist := (derivedLowerShriek.{0,0} (g₀) J R).map_distinguished T (Stacks.DerivedIndexing.singleTrianglePlus_distinguished _)
  have dim : topologicalKrullDim (Yg) ≤ (1 : ℕ) := by
    change topologicalKrullDim (PrimeSpectrum (Polynomial K)) ≤ 1
    rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    simp
  have : LocallyOfFiniteType (g₀) := locallyOfFiniteType_specPolynomial K
  have van := isZero_homology_derivedLowerShriek_of_two_mul_lt R K (g₀) J 1 dim (kernel a ⊗ N) 3 (by decide)
  exact ((H 0).homologySequence_exact₃ _ dist 2 3 (by decide)).isZero_X₂
    (zero.eq_of_src _ _) (van.eq_of_tgt _ _)
end Quotient

variable {k : Type} [Field k] [Fintype k] [Algebra k K] {n : ℕ}
  (q f : Poly k (n+1)) (v : Vec k n) (hq : q.IsHomogeneous 2) (hf : f.IsHomogeneous 3)
  (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0})
  (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (Stacks.ArtinSchreier.cover k (Polynomial k) Polynomial.X))
  (i m : ℕ)
local notation "P" => quadricCubic q f v hq hf
local notation "Q" => quadricCubic (map (algebraMap k K) q) (map (algebraMap k K) f) (extendVec (algebraMap k K) v) (hq.map _) (hf.map _)
local notation "Y" => Spec (.of (Polynomial k))
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "A" => characterOrderLevel ι ψ (m+1)
local notation "E" => extendCoeff (Y) (algebraMap ℤ_[2] (A))
local notation "row" => (E).obj ((directImageTower 2 (P).projection i).obj (op m))
local notation "up" => sheafCompose (Y).smallEtaleTopology (ModuleCat.uliftFunctor.{1,0} (A))
local notation "pb" => etaleModuleInverseImage.{0,0} (A) (u)
local notation "N" => (pb).obj (affineLineArtinSchreierSheaf k (A) (orderTraceCharacterLevel ι ψ k (m+1)) B o)

/-- The critical lower row needs only a surjection of arithmetic
coefficient sheaves at its own precision, before the phase twist. -/
theorem properRowCompactTwo_of_arithmeticQuotient (J : CompactificationOf (Over.mk (g₀))) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (top : (P).finiteTopVanishes) (a : (up).obj (row) ⟶ properCoefficientRow (P).projection (A) i) [Epi a] :
    IsZero ((H 2).obj ((derivedLowerShriek.{0,0} (g₀) J (A)).obj
      ((sg).obj ((properCoefficientRow (Q).projection (A) i) ⊗ (N))))) := by
  let e := (liftedModuleInverseImage (A) (u)).app (row)
  let h := quadricCubic_orderRowBaseChange (K := K) q f v hq hf (A) i
  let b := e.inv ≫ (pb).map a ≫ h.hom
  let := etaleModuleInverseImage_preservesFiniteColimits (A) (u)
  have : Epi ((pb).map a) := (pb).map_epi a
  have : Epi b := epi_comp e.inv ((pb).map a ≫ h.hom)
  exact compactTwo_zero_of_quotient J (N)
    (isExactTensorRight_of_isLocallyFreeEtaleModule (parameterCharacter_lisse ι ψ (m+1) B o))
    b (top.derivedOrderCompactTwo (P) ι ψ B o J odd nt i m)

end DimensionGrowth.Katz.ProjectivePencil
