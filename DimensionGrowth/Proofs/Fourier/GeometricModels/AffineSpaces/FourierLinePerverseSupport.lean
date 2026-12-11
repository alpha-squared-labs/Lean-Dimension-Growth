/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.Normalization.FourierNormalizedLine
public import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.PunctualEtaleModule
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTwistNoConstantQuotientProof
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.ConstructibleKernelCokernel
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierTransformPunctual
import StacksFrontier.Algebra.Homology.DerivedCategory.CompositeDegreeVanishing

/-! The upper middle-perverse support condition on the affine line for the
normalized finite Fourier–Deligne integral. -/

public noncomputable section
open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated AlgebraicGeometry
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard fourierTransformCommShift isTriangulated_fourierTransform
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false
set_option maxHeartbeats 600000
variable (k Λ : Type) [Field k] [Fintype k] [CommRing Λ] [Finite Λ]
    (ψ : AddChar k Λ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (affineLineStructureMap k)))
local notation "A₀" => EtaleModules.{0,0} Λ (Spec (.of (Polynomial k)))
local notation "D₀" => DerivedCategory.Plus (A₀)
local notation "Φ" => fourierTransform k Λ ψ B o j
local notation "N" => normalizedLineTransform k Λ ψ B o j
local notation "H" i:arg => DerivedCategory.Plus.homologyFunctor (A₀) i

/-- The upper perverse support condition on a curve: positive cohomology
vanishes, and ordinary degree zero is supported on a finite set of points. -/
@[expose] def lineUpperSupport (X : D₀) : Prop :=
  (∀ i : ℤ, 0 < i → IsZero ((H i).obj X)) ∧ IsPunctualEtaleModule Λ ((H 0).obj X)

/-- Remove the normalization shift before computing ordinary cohomology. -/
def lineNormalizedHomology (X : D₀) (i : ℤ) :
    (H i).obj ((N).obj X) ≅ (H (1+i)).obj ((Φ).obj X) :=
  ((H 0).shiftIso 1 i (1+i) rfl).app _

/-- Cohomology of the normalized transform of a sheaf placed in degree q. -/
def lineShiftedSingle (M : A₀) (q i d : ℤ) (hd : -q + (1+i) = d) :
    (H i).obj ((N).obj ((DerivedCategory.Plus.singleFunctor (A₀) q).obj M)) ≅
      (H d).obj ((Φ).obj ((DerivedCategory.Plus.singleFunctor (A₀) 0).obj M)) := by
  let M₀ := (DerivedCategory.Plus.singleFunctor (A₀) 0).obj M
  let eq : (DerivedCategory.Plus.singleFunctor (A₀) q).obj M ≅ M₀⟦-q⟧ :=
    (((DerivedCategory.Plus.singleFunctors (A₀)).shiftIso (-q) q 0 (by omega)).app M).symm
  exact ((H 0).shiftIso 1 i (1+i) rfl).app _ ≪≫
    (H (1+i)).mapIso ((Φ).mapIso eq ≪≫ ((Φ).commShiftIso (-q)).app M₀) ≪≫
    ((H 0).shiftIso (-q) (1+i) d hd).app _

/-- The top unnormalized Fourier cohomology of a constructible sheaf is punctual. -/
theorem lineFourierTop_punctual (zeroSum : ∑ a : k, ψ a = 0) (unit : IsUnit (Fintype.card k : Λ))
    (M : A₀) (hc : IsConstructibleEtaleModule Λ M) :
    IsPunctualEtaleModule Λ ((H 2).obj ((Φ).obj ((DerivedCategory.Plus.singleFunctor (A₀) 0).obj M))) := by
  obtain ⟨V,ne,loc,_⟩ := exists_opens_isFiniteTypeLocallyConstant_of_isConstructibleEtaleModule Λ hc hc
  have : Nonempty V.toScheme := ne.to_subtype
  exact fourierGenericCoinvariantVanishingInput k Λ ψ B o zeroSum unit j M V.ι loc

/-- The normalized integral preserves the upper middle-perverse support
condition for bounded constructible complexes on the affine line. -/
theorem normalizedLine_upperSupport (X : D₀) (a : ℤ) (n : ℕ) (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (zeroSum : ∑ a : k, ψ a = 0) (unit : IsUnit (Fintype.card k : Λ))
    (hX : lineUpperSupport k Λ X) (hc : IsConstructibleEtaleModule Λ ((H (-1)).obj X)) :
    lineUpperSupport k Λ ((N).obj X) := by
  let F := (Φ) ⋙ shiftFunctor (D₀) (1:ℤ)
  let G := (Φ) ⋙ DerivedCategory.Plus.ι
  obtain ⟨V,jV,openV,neV,hV⟩ := hX.2
  have single (i q : ℤ) (nonnegative : 0 ≤ i) (exc : i ≠ 0 ∨ q ≠ -1) :
      IsZero ((H i).obj (F.obj ((DerivedCategory.Plus.singleFunctor (A₀) q).obj ((H q).obj X)))) := by
    by_cases pos : 0 < q
    · exact (H i).map_isZero (F.map_isZero ((DerivedCategory.Plus.singleFunctor (A₀) q).map_isZero (hX.1 q pos)))
    refine IsZero.of_iso ?_ (lineShiftedSingle k Λ ψ B o j _ q i (1+i-q) (by omega))
    by_cases z : q = 0
    · subst q
      exact isZero_homology_fourierTransform_of_isZero_inverseImage k Λ ψ B o j _ jV hV _ (by omega)
    · exact isZero_homology_fourierTransform_of_two_lt k Λ ψ B o j _ _ (by omega)
  constructor
  · intro i pos
    refine IsZero.of_iso ?_ (lineNormalizedHomology k Λ ψ B o j X i)
    exact Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded G (1+i) a n X lo hi
      (fun q _ _ ↦ (single i q pos.le (Or.inl pos.ne')).of_iso (lineNormalizedHomology k Λ ψ B o j _ i).symm)
  · obtain ⟨U,jU,openU,neU,hU⟩ := lineFourierTop_punctual k Λ ψ B o j zeroSum unit _ hc
    refine ⟨U,jU,openU,neU,?_⟩
    let f := etaleModuleDerivedInverseImagePlus.{0,0} Λ jU
    let G' := ((Φ) ⋙ f) ⋙ DerivedCategory.Plus.ι
    obtain ⟨e⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ jU ((Φ).obj X) 1
    refine IsZero.of_iso ?_ (((etaleModuleInverseImage.{0,0} Λ jU).mapIso (lineNormalizedHomology k Λ ψ B o j X 0)) ≪≫ e.symm)
    apply Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded G' 1 a n X lo hi
    intro q _ _
    obtain ⟨e'⟩ := nonempty_homology_etaleModuleDerivedInverseImagePlus_iso Λ jU
      ((Φ).obj ((DerivedCategory.Plus.singleFunctor (A₀) q).obj ((H q).obj X))) 1
    refine IsZero.of_iso ?_ (e' ≪≫ (etaleModuleInverseImage.{0,0} Λ jU).mapIso (lineNormalizedHomology k Λ ψ B o j _ 0).symm)
    by_cases ex : q = -1
    · subst q
      exact hU.of_iso ((etaleModuleInverseImage.{0,0} Λ jU).mapIso
        (lineShiftedSingle k Λ ψ B o j _ (-1) 0 2 (by decide)))
    · exact (etaleModuleInverseImage.{0,0} Λ jU).map_isZero (single 0 q le_rfl (Or.inr ex))

end DimensionGrowth.Fourier
