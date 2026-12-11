/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorInversion
public import DimensionGrowth.Proofs.Fourier.LocalSystems.Cohomology.FourierCohomologySlices
import StacksFrontier.Algebra.Homology.DerivedCategory.PlusTwoDegreeTriangle
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.FourierInversionExact

/-! Finite-coefficient inversion on the ordinary cohomology sheaves of
bounded constructible complexes in arbitrary vector dimension. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard Sheaf.monoidalCategory isMonoidal_W_etaleModules
  etaleModuleInverseImage_preservesFiniteLimits etaleModuleInverseImage_preservesFiniteColimits
  Functor.commShiftRightDerivedFunctorPlus Functor.isTriangulated_rightDerivedFunctorPlus
  fourierVectorIntegralCommShift fourierVectorIntegralTriangulated
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "H" i => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "S" q => DerivedCategory.Plus.singleFunctor (Sh) q
local notation "F" => normalizedVectorTransform k m Λ ψ B o j
local notation "G" => (F) ⋙ (F)
local notation "U" => fourierVectorIntegral k m Λ ψ B o j
local notation "J" => (U) ⋙ (U)
local notation "d" => 2*(m:ℤ)
local notation "v" => vectorNegation k m
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b

private def squareDegree (X : DerivedCategory.Plus (Sh)) (i : ℤ) :
    (H i).obj ((G).obj X) ≅ (H ((d)+i)).obj ((J).obj X) :=
  (H i).mapIso ((shiftFunctor _ (m:ℤ)).mapIso (((U).commShiftIso (m:ℤ)).app ((U).obj X)) ≪≫
    ((shiftFunctorAdd' _ (m:ℤ) m (d) (by omega)).app ((J).obj X)).symm) ≪≫
    ((H 0).shiftIso (d) i ((d)+i) rfl).app ((J).obj X)

variable (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
  (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))

include jl sum unit in
/-- At a geometric frequency obtained by negation, the order of each ordinary
cohomology stalk of the normalized square equals the original stalk order. -/
theorem normalizedVectorSquare_stalkCard (X : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (co : ∀ i, a ≤ i → i ≤ a+n → IsConstructibleEtaleModule Λ ((H i).obj X))
    (i : ℤ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ (V)) :
    let Γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))
    Nat.card (Γ.obj ((I (w ≫ (v))).obj ((H i).obj ((G).obj X)))) =
      Nat.card (Γ.obj ((I w).obj ((H i).obj X))) := by
  let Γ := etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))
  let atOut := (I (w ≫ (v))) ⋙ Γ
  let atIn := (I w) ⋙ Γ
  have off (q : ℤ) (l : a ≤ q) (u : q ≤ a+n) (r : ℤ) (ne : r ≠ q) :
      IsZero ((H ((d)+r)).obj ((J).obj ((S q).obj ((H q).obj X)))) := by
    obtain ⟨N,⟨e⟩,_⟩ := normalizedVectorSquare_constructible k m ψ B o j jl sum unit _ (co q l u)
    let s := (Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (J) q ((d)+r) ((d)+(r-q)) (by omega) ((H q).obj X)).some
    let T := (S 0).obj ((etaleModuleDirectImage.{0,0} Λ (v)).obj N)
    have zero : IsZero ((H (r-q)).obj T) := by
      rcases lt_or_gt_of_ne ne with h|h
      · exact DerivedCategory.Plus.isZero_homology_of_isGE T 0 _ (by omega)
      · exact DerivedCategory.Plus.isZero_homology_of_isLE T 0 _ (by omega)
    exact zero.of_iso (s ≪≫ (squareDegree k m ψ B o j _ (r-q)).symm ≪≫ (H (r-q)).mapIso e)
  by_cases inside : a ≤ i ∧ i ≤ a+n
  · let M := (H i).obj X
    obtain ⟨N,⟨e⟩,card⟩ := normalizedVectorSquare_constructible k m ψ B o j jl sum unit M (co i inside.1 inside.2)
    let reduce := (homologyIso_of_concentratedSlices (J) (d) a n X lo hi off i inside.1 inside.2).some
    let shift := (Stacks.DerivedCategoryPlus.nonempty_homology_map_singleFunctor_iso (J) i ((d)+i) ((d)+0) (by omega) M).some
    let sheaf := squareDegree k m ψ B o j X i ≪≫ reduce ≪≫ shift ≪≫
      (squareDegree k m ψ B o j _ 0).symm ≪≫ (H 0).mapIso e ≪≫ (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso 0).app _
    have : UniversalHomeomorphism (v) :=
      (universalHomeomorphism_iff_integral_universallyInjective_surjective (v)).mpr
        ⟨inferInstance,inferInstance,⟨(Scheme.homeoOfIso (asIso (v))).surjective⟩⟩
    have := isEquivalence_etaleModuleDirectImage_of_universalHomeomorphism.{0,0} Λ (v)
    let adj := etaleModuleInverseImageAdj.{0,0} Λ (v)
    have := adj.isEquivalence_left_of_isEquivalence_right
    let transport := (etaleModuleInverseImageCompIso Λ w (v)).app _ ≪≫ (I w).mapIso (asIso (adj.counit.app N))
    exact (Nat.card_congr (atOut.mapIso sheaf ≪≫ Γ.mapIso transport).toLinearEquiv.toEquiv).trans (card Ω w)
  · have zero := Stacks.CompositeDegreeVanishing.isZero_homology_map_obj_of_bounded
        ((J) ⋙ DerivedCategory.Plus.ι) ((d)+i) a n X lo hi (fun q l u ↦ off q l u i (by rintro rfl; exact inside ⟨l,u⟩))
    have input : IsZero ((H i).obj X) := by
      by_cases l : i < a
      · exact DerivedCategory.Plus.isZero_homology_of_isGE X a i l
      · exact DerivedCategory.Plus.isZero_homology_of_isLE X (a+n) i (by omega)
    exact Nat.card_congr ((atOut.map_isZero (zero.of_iso (squareDegree k m ψ B o j X i))).iso (atIn.map_isZero input)).toLinearEquiv.toEquiv

end DimensionGrowth.Fourier
