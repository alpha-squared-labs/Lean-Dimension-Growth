/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldCoordinateUpper
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Coefficients.FourierFieldSquareCohomology
public import DimensionGrowth.Proofs.Fourier.RankSupport.FiniteFibres.FourierFiniteSupportHeart
import all DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorUpperReflection
import all DimensionGrowth.Proofs.Fourier.RankSupport.FrequencyLoci.FourierKernelUpperSupport
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.DerivedLowerShriek.ThickeningInvariance

/-! On the whole geometric bounded constructible category, the normalized
Fourier transform preserves and reflects the perverse support bound. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000
local instance (Λ : Type) [CommRing Λ] (X : Scheme.{0}) : HasSheafify X.smallEtaleTopology (ModuleCat.{1} Λ) :=
  hasSheafifyEtale X Λ
variable (k Ω : Type) [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [Countable Ω] (m : ℕ)
    {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase Ω m)))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ c : k, ψ c = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "P" => vectorBoundedConstructible Ω m Λ
local notation "F" => fieldBoundedCoordinateFourier k Ω m ψ B o j
local notation "U" t:arg => vectorUpperCondition Ω m Λ t
local notation "A" => MvPolynomial (Fin m) Ω
local notation "V" => Spec (.of (A))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "v" => vectorNegation Ω m
local notation "D" => etaleModuleDirectImage.{0,0} Λ (v)
local notation "I" => etaleModuleInverseImage.{0,0} Λ (v)
local notation "O" => orientationTwist k Λ (A) jl m (𝟙_ (Sh))
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (Sh) i

include sum unit in
private theorem fieldBounded_upper (X : (P).FullSubcategory) (t : ℤ) (upper : (U t) X) : (U t) ((F).obj X) := by
  obtain ⟨⟨⟨a,l⟩,⟨b,h⟩⟩,_⟩ := X.property
  exact fieldCoordinate_upperSupport k Ω m Λ ψ B o unit sum j X.obj a t (b-a).toNat
    ((DerivedCategory.Plus.isGE_iff ..).mpr l) ((DerivedCategory.Plus.isLE_iff ..).mpr (fun i hi ↦ h i (by omega))) upper

include jl sum unit in
/-- Reflection tests the Fourier square at the negated geometric point.
The orientation line can be untwisted even for a ramified coefficient ring. -/
theorem fieldBoundedCoordinateFourier_upper_iff (X : (P).FullSubcategory) (t : ℤ) :
    (U t) ((F).obj X) ↔ (U t) X := by
  refine ⟨?_,fieldBounded_upper k Ω m ψ B o j sum unit X t⟩
  intro out i s n hn high
  let neg := s.map (v)
  let stalk (g : GeometricPoint (V)) := etaleModuleForgetAb.{0,0} Λ (V) ⋙ smallEtaleStalkAb g.hom
  have z := fieldBounded_upper k Ω m ψ B o j sum unit ((F).obj X) t out i neg n
    (hn.trans (vectorNegation_residueTrdeg_le Ω m (s.hom default))) high
  let M := (H i).obj X.obj
  let T := M ⊗ (O)
  have z' : IsZero ((stalk neg).obj ((D).obj T)) :=
    z.of_iso ((stalk neg).mapIso (fieldCoordinateSquare_homologyIso k Ω m ψ B o j jl sum unit X i)).symm
  have pull := stalk_pullback_zero Λ (v) s ((D).obj T) z'
  have : UniversalHomeomorphism (v) :=
    (universalHomeomorphism_iff_integral_universallyInjective_surjective (v)).mpr
      ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso (v))).surjective⟩⟩
  have : (D).IsEquivalence := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ (v)
  have eq : (I).obj ((D).obj T) ≅ T := (asIso (etaleModuleInverseImageAdj.{0,0} Λ (v)).counit).app T
  have tens : IsZero ((stalk s).obj T) := pull.of_iso ((stalk s).mapIso eq).symm
  obtain ⟨N,_,⟨inv⟩⟩ := orientation_inverse k Λ (A) jl unit m
  let untwist : T ⊗ N ≅ M := (α_ M (O) N) ≪≫ (Iso.refl M ⊗ᵢ inv) ≪≫ (ρ_ M)
  exact (stalk_tensor_zero Λ s T N tens).of_iso ((stalk s).mapIso untwist).symm

end DimensionGrowth.Fourier
