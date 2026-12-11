/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Geometry.KatzPencilCriticalKernel
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.BoundedBelowCoreflection
import StacksFrontier.Algebra.Homology.DerivedCategory.TruncGELTSingle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.Boundedness
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformAmplitude
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field

/-! The compact Leray terms on the proper presentation of Katz's affine
phase. The individual rows use the ordinary cohomology sheaves of the
proper pencil, before tensoring with the chosen character. -/
@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory AlgebraicGeometry
open Stacks.EtaleCohomology Stacks.ArtinSchreier
namespace DimensionGrowth.Katz.ProjectivePencil
open BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Postnikov
variable {R : Type} [CommRing R] {X Y : Scheme.{0}} (g : X ⟶ Y)
    (L : CompactificationOf (Over.mk g)) (N : EtaleModules.{0,0} R X) (exactN : IsExactTensorRight R N)
    (C : DerivedCategory.Plus (EtaleModules.{0,0} R X))
local notation "S" => derivedLowerShriek.{0,0} g L R
local notation "T" => etaleModuleDerivedTensorRight R N exactN
local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor _ n
local notation "sg" n:arg => DerivedCategory.Plus.singleFunctor _ n

/-- Compact Postnikov induction with the phase tensor outside the
cohomology sheaf. Only the nonnegative proper degrees up to d are needed. -/
theorem properTwistIntegral_of_rows [C.IsGE 0] (d : ℕ)
    (rows : ∀ q : ℕ, q ≤ d → IsZero ((H ((d : ℤ)-q)).obj
      ((S).obj ((sg 0).obj (((H (q : ℤ)).obj C) ⊗ N))))) :
    IsZero ((H (d : ℤ)).obj ((S).obj ((T).obj C))) := by
  let P := tensorRight N
  have := exactN.1
  have := exactN.2.1
  have := exactN.2.2
  let G := P.mapDerivedCategoryPlus ⋙ (S) ⋙ DerivedCategory.Plus.ι
  apply Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_isZero_single G _ C 0 (d : ℤ)
  · intro q le
    by_cases pos : 0 ≤ q
    · lift q to ℕ using pos
      let A := (H (q : ℤ)).obj C
      let e := (Stacks.DerivedFunctor.exactMapDerivedCategoryPlusSingle P (q : ℤ)).app A
      let shift := (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIsoOfEq (S)
        ((d : ℤ)-q) q (d : ℤ) (by omega)).app (P.obj A)
      exact (rows q (by omega)).of_iso ((H (d : ℤ)).mapIso ((S).mapIso e) ≪≫ shift)
    · have zero := DerivedCategory.Plus.isZero_homology_of_isGE C 0 q (by omega)
      exact (DerivedCategory.homologyFunctor _ (d : ℤ)).map_isZero (G.map_isZero ((sg q).map_isZero zero))
  · intro K i low
    have := P.isGE_mapDerivedCategoryPlus_obj K i low
    apply (DerivedCategory.Plus.isGE_ι_obj_iff ..).mpr
    exact isGE_derivedLowerShriek_obj R g L (P.mapDerivedCategoryPlus.obj K) i
end Postnikov

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] {n : ℕ}
    (Q F : Poly K (n+1)) (v : Vec K n) (hq : Q.IsHomogeneous 2) (hf : F.IsHomogeneous 3)
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ) (odd : ringChar k ≠ 2) (nt : ψ ≠ 1)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
local notation "P" => quadricCubic Q F v hq hf
local notation "f" => (P).projection
local notation "g" => Spec.algebraMap K (Polynomial K)
local notation "u" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K)))
local notation "jU" => affineChartOpenImmersion Q F v hq hf
local notation "phase" => Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk (affineChartIdeal Q F)).comp
  (Polynomial.eval₂RingHom MvPolynomial.C (linForm v))))
local notation "Rₘ" => characterOrderLevel ι ψ m
local notation "AS" => affineLineArtinSchreierSheaf k (Rₘ) (orderTraceCharacterLevel ι ψ k m) B o
local notation "pb" a:arg => etaleModuleInverseImage.{0,0} (Rₘ) a
local notation "N" => (pb (u)).obj (AS)
local notation "sg" => DerivedCategory.Plus.singleFunctor _ 0
local notation "H" n:arg => DerivedCategory.Plus.homologyFunctor _ n
local notation "shr" a:arg j:arg => derivedLowerShriek.{0,0} a j (Rₘ)
local notation "C" => (etaleModuleDerivedDirectImage.{0,0} (Rₘ) (f)).obj ((sg).obj (𝟙_ _))

include odd nt in
theorem affineChartPhase_properRows (M : CompactificationOf (Over.mk ((f) ≫ (g))))
    (L : CompactificationOf (Over.mk (g))) (d : ℕ)
    (rows : ∀ q : ℕ, q ≤ d → IsZero ((H ((d : ℤ)-q)).obj
      ((shr (g) L).obj ((sg).obj (((H (q : ℤ)).obj (C)) ⊗ (N)))))) :
    IsZero ((H (d : ℤ)).obj ((shr ((jU) ≫ (f) ≫ (g)) (M.restrictOpen (jU))).obj
      ((sg).obj ((pb ((phase) ≫ (u))).obj (AS))))) := by
  have : (C).IsGE 0 := Functor.isGE_rightDerivedFunctorPlus_obj (etaleModuleDirectImage.{0,0} (Rₘ) (f)) _ 0
  let e := (affineChartPhase_properIntegral Q F v hq hf ι ψ m B o odd nt M L).some
  exact (properTwistIntegral_of_rows (g) L (N)
    (isExactTensorRight_of_isLocallyFreeEtaleModule (parameterCharacter_lisse ι ψ m B o)) (C) d rows).of_iso ((H (d : ℤ)).mapIso e)

local notation "Fq" q:arg => (H (q : ℤ)).obj (C)
local notation "G₀" => EtaleModules.{0,0} (Rₘ) (Spec (.of K))
local notation "Y₀" => Spec (.of (Polynomial K))
variable [IsAlgClosed K]

include odd nt in
/-- Above the critical total degree the three possible parameter degrees
reduce to one top compact group immediately below the threshold, the
surjective critical row, and constancy of the higher proper images. -/
theorem affineChartPhase_highDegree (M : CompactificationOf (Over.mk ((f) ≫ (g))))
    (L : CompactificationOf (Over.mk (g))) (c : ℕ) {Z U : Scheme.{0}} (i : Z ⟶ (Y₀))
    [IsClosedImmersion i] [IsFinite (i ≫ (g))] (v₀ : U ⟶ (Y₀)) [IsOpenImmersion v₀]
    (boundary : Set.range v₀.base = (Set.range i.base)ᶜ)
    (top : ∀ q : ℕ, q+1 = c → IsZero ((H 2).obj ((shr (g) L).obj ((sg).obj ((Fq q) ⊗ (N))))))
    (critical : ∃ (G : G₀) (a : (Fq c) ⟶ (pb (g)).obj G), IsConstructibleEtaleModule (Rₘ) G ∧ Epi a ∧
      IsIso ((etaleModuleRestriction.{0,0} (Rₘ) v₀).map a))
    (higher : ∀ q : ℕ, c < q → ∃ G : G₀, IsConstructibleEtaleModule (Rₘ) G ∧ Nonempty ((Fq q) ≅ (pb (g)).obj G))
    (d : ℕ) (hd : c < d) :
    IsZero ((H (d : ℤ)).obj ((shr ((jU) ≫ (f) ≫ (g)) (M.restrictOpen (jU))).obj
      ((sg).obj ((pb ((phase) ≫ (u))).obj (AS))))) := by
  apply affineChartPhase_properRows Q F v hq hf ι ψ m odd nt B o M L d
  intro q le
  rcases lt_trichotomy q c with less | rfl | more
  · by_cases outside : 2 < (d : ℤ)-q
    · have dim : topologicalKrullDim (Y₀) ≤ (1 : ℕ) := by
        change topologicalKrullDim (PrimeSpectrum (Polynomial K)) ≤ 1
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,Polynomial.ringKrullDim_of_isNoetherianRing,
          ringKrullDim_eq_zero_of_field]
        simp
      have : LocallyOfFiniteType (g) := locallyOfFiniteType_specPolynomial K
      exact isZero_homology_derivedLowerShriek_of_two_mul_lt (Rₘ) K (g) L 1 dim _ _ (by omega)
    · rw [show (d : ℤ)-q = 2 by omega]
      exact top q (by omega)
  · obtain ⟨G,a,cg,epiA,onOpen⟩ := critical
    let e := (parameterSurjectiveRow_integral ι ψ m odd nt B o L i v₀ boundary _ G cg a).some
    exact (DerivedCategory.Plus.isZero_homology_of_isLE _ 0 ((d : ℤ)-q) (by omega)).of_iso ((H ((d : ℤ)-q)).mapIso e)
  · obtain ⟨G,cg,⟨e⟩⟩ := higher q more
    let eq := (shr (g) L).mapIso ((sg).mapIso ((MonoidalCategory.tensorRight (N)).mapIso e))
    have van := parameterConstantTwist_zero ι ψ m odd nt B o L G cg
    exact (H ((d : ℤ)-q)).map_isZero (van.of_iso eq)

end DimensionGrowth.Katz.ProjectivePencil
