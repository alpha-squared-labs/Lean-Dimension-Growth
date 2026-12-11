/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.Perverse.CurvesAndSurfaces.FourierPerverseCurvePullbackLisse
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Trace.RepresentationSheafEffacementCriterion
import StacksFrontier.Homology.DerivedIndexing.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.Duality.LisseExtVanishing

/-! Ordinary R¹ and the three-dimensional middle-perverse truncation when
the bottom local system is pulled back from a smooth curve parameter. -/
public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] moduleCat_hasLimitsOfSize HasDerivedCategory.standard
  hasSheafify_over_etaleModules_locallyConstantSections
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [IsAlgClosed k] {U Cb : Scheme.{0}} (p : Cb ⟶ Spec (.of k))
    [IsProper p] (j : U ⟶ Cb) [IsOpenImmersion j] [IsCurve k (j ≫ p)] [Smooth (j ≫ p)]
    (ℓ a : ℕ) [Fact ℓ.Prime] (hi : IsUnit (ℓ : k))
local notation "R" => ZMod (ℓ^(a+1))
local notation "V" m:arg => Spec (.of (MvPolynomial (Fin m) k))
local notation "D" f:arg => etaleModuleDirectImage.{0,0} (R) f
local notation "I" f:arg => etaleModuleInverseImage.{0,0} (R) f
include p hi

/-- Constructibility of the ordinary R¹ of a pullback local system over
each nonempty open falling inside the curve parameter's lisse locus. -/
theorem vectorOpen_firstDirectImage_of_curveParameter (m : ℕ)
    (φ : (V m) ⟶ Cb) [Smooth φ] (W : (V m).Opens) (ne : (W : Set (V m)).Nonempty)
    (w : W.toScheme ⟶ U) (fac : w ≫ j = W.ι ≫ φ) (L : EtaleModules.{0,0} (R) U)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R) U.smallEtaleTopology L) :
    IsConstructibleEtaleModule (R) (((D W.ι).rightDerived 1).obj ((I w).obj L)) := by
  have : Nonempty W.toScheme := ne.to_subtype
  have : IsIntegral W.toScheme := isIntegral_of_isOpenImmersion W.ι
  obtain ⟨S,Z,v,t,f,q,n,M,fv,ev,sv,ns,ot,ff,iz,sm,base,fg,⟨triv⟩⟩ :=
    curveParameter_smoothTrivializingModel k p j (R) φ W.ι w fac L loc
  let F := (I w).obj L
  have ls := isFiniteTypeLocallyConstant_etaleModuleInverseImage_of_hom w (R) L loc
  let h := (etaleModuleInverseImageAdj.{0,0} (R) v).unit.app F
  have : Mono h := mono_etaleModuleInverseImageAdj_unit_app (R) v F
  let A := ShortComplex.mk h (cokernel.π h) (cokernel.condition h)
  have ex : A.ShortExact := ⟨ShortComplex.exact_cokernel _⟩
  have lc := Stacks.ConstantSheaf.isFiniteTypeLocallyConstantModuleSheaf_cokernel.{0,1,0,0} _ (R) h ls
    (isFiniteTypeLocallyConstant_directImage_inverseImage (R) v F ls)
  let P := IsConstructibleEtaleModule (X:=(V m)) (R)
  have : P.IsSerreClass := constructibleSerre (R) (V m)
  let δ := Stacks.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (D W.ι)
  apply P.prop_X₂_of_exact (δ.exact_δ₂ ex 0)
  · exact P.prop_of_iso ((D W.ι).rightDerivedZeroIsoSelf.app A.X₃).symm
      (vectorLisse_denseDirectImage_constructible k m (R) W ne _ lc)
  · apply P.prop_of_iso (finitePrefix_rightDerivedDirectImageIso (R) v W.ι _ 1 ≪≫
      ((D W.ι).rightDerived 1).mapIso ((D v).mapIso triv.symm))
    rw [base]
    exact smoothProperModel_firstDirectImage_arbitraryBoundary k ℓ hi q f n t a M fg

local notation "P" => vectorBoundedConstructible k 3 (R)
local notation "upper" => vectorUpperCondition k 3 (R) 0
local notation "H" idx:arg => DerivedCategory.Plus.homologyFunctor (EtaleModules.{0,0} (R) (V 3)) idx

/-- The actual middle-perverse truncation on three-space for every complex
in the remaining ordinary window whose generic bottom sheaf comes from a
smooth curve parameter. The two higher sheaves need only be lisse there. -/
theorem threeSpacePerverseTruncation_of_curveParameter (K : (P).FullSubcategory)
    (ge : K.obj.IsGE (-2)) (le : K.obj.IsLE 0) (φ : (V 3) ⟶ Cb) [Smooth φ]
    (W : (V 3).Opens) (ne : (W : Set (V 3)).Nonempty) (w : W.toScheme ⟶ U)
    (fac : w ≫ j = W.ι ≫ φ)
    (ls : ∀ idx : ℤ, -2 ≤ idx → idx ≤ 0 → Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R)
      W.toScheme.smallEtaleTopology ((I W.ι).obj ((H idx).obj K.obj)))
    (L : EtaleModules.{0,0} (R) U)
    (loc : Stacks.ConstantSheaf.IsFiniteTypeLocallyConstant (R) U.smallEtaleTopology L)
    (e : (I w).obj L ≅ (I W.ι).obj ((H (-2:ℤ)).obj K.obj)) :
    (upper).extensionProduct (upper).rightOrthogonal K := by
  apply threeSpacePerverseTruncation_of_denseFirstDirectImage k _ (by simpa using hi.pow (a+1)) K ge le W ne ls
  exact (IsConstructibleEtaleModule (X:=(V 3)) (R)).prop_of_iso (((D W.ι).rightDerived 1).mapIso e)
    (vectorOpen_firstDirectImage_of_curveParameter k p j ℓ a hi 3 φ W ne w fac L loc)

end DimensionGrowth.Fourier
