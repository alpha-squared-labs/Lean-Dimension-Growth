/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.FiniteFieldAnalysis.LinearAlgebra.FourierVectorCohomology
public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierLineConstructibleHeart
import StacksFrontier.Homology.DerivedCategory.IsZero
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.FourierDeligne.InverseImageFamilyVanishing

/-! Conservativity of a single normalized finite Fourier transform in every
dimension, using stalks of the original complex and the square. -/

public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
  Stacks.ArtinSchreier Stacks.EtaleCohomology
namespace DimensionGrowth.Fourier
attribute [local instance] HasDerivedCategory.standard
  fourierVectorIntegralCommShift fourierVectorIntegralTriangulated
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (k : Type) [Field k] [Fintype k] (m : ℕ) {Λ : Type} [CommRing Λ] [Finite Λ] (ψ : AddChar k Λ)
    (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (j : CompactificationOf (Over.mk (fourierVectorBase k m)))
    (jl : CompactificationOf (Over.mk (affineLineStructureMap k)))
    (sum : ∑ b : k, ψ b = 0) (unit : IsUnit (Fintype.card k : Λ))
local notation "V" => Spec (.of (MvPolynomial (Fin m) k))
local notation "Sh" => EtaleModules.{0,0} Λ (V)
local notation "H" i => DerivedCategory.Plus.homologyFunctor (Sh) i
local notation "F" => normalizedVectorTransform k m Λ ψ B o j
local notation "U" => fourierVectorIntegral k m Λ ψ B o j
local notation "I" b => etaleModuleInverseImage.{0,0} Λ b
local notation "v" => vectorNegation k m

omit [Finite Λ] in
private theorem isZero_iff_stalkOrders {Y : Scheme.{0}} (M : EtaleModules.{0,0} Λ Y) :
    IsZero M ↔ ∀ (Ω : Type) [Field Ω] [IsAlgClosed Ω] (w : Spec (.of Ω) ⟶ Y),
      Nat.card ((etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))).obj ((I w).obj M)) = 1 := by
  constructor
  · intro h Ω _ _ w
    have z := (etaleModuleGlobalSections.{0,0} Λ (Spec (.of Ω))).map_isZero ((I w).map_isZero h)
    exact Nat.card_eq_one_iff_unique.mpr ⟨ModuleCat.isZero_iff_subsingleton.mp z,inferInstance⟩
  · intro h
    apply isZero_of_forall_isZero_etaleModuleInverseImage Λ
      (fun x : Y ↦ (GeometricPoint.ofPoint Y x).hom) (iUnion_range_geometricPoint_ofPoint Y)
    intro x
    let w := GeometricPoint.ofPoint Y x
    let Ω := w.residueField
    let N := (I w.hom).obj M
    have z := ModuleCat.isZero_iff_subsingleton.mpr (Nat.card_eq_one_iff_unique.mp (h Ω w.hom)).1
    exact ((constantSheaf (Spec (.of Ω)).smallEtaleTopology (ModuleCat.{1} Λ)).map_isZero z).of_iso
      (etaleModuleConstantSheafGlobalSectionsIso Λ Ω N).symm

include jl sum unit in
/-- The square detects and preserves vanishing in each ordinary cohomological degree. -/
theorem normalizedVectorSquare_vanishes_iff (X : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (co : ∀ i, a ≤ i → i ≤ a+n → IsConstructibleEtaleModule Λ ((H i).obj X)) (i : ℤ) :
    IsZero ((H i).obj ((F).obj ((F).obj X))) ↔ IsZero ((H i).obj X) := by
  rw [isZero_iff_stalkOrders, isZero_iff_stalkOrders]
  constructor
  · intro z Ω _ _ w
    exact (normalizedVectorSquare_stalkCard k m ψ B o j jl sum unit X a n lo hi co i w).symm.trans (z Ω (w ≫ (v)))
  · intro z Ω _ _ w
    have c := (normalizedVectorSquare_stalkCard k m ψ B o j jl sum unit X a n lo hi co i (w ≫ (v))).trans (z Ω (w ≫ (v)))
    simpa only [Functor.comp_obj,Category.assoc,vectorNegation_involutive,Category.comp_id] using c

include jl sum unit in
/-- One transform detects the zero bounded constructible complex. -/
theorem normalizedVector_detectsZero (X : DerivedCategory.Plus (Sh)) (a : ℤ) (n : ℕ)
    (lo : X.IsGE a) (hi : X.IsLE (a+n))
    (co : ∀ i, a ≤ i → i ≤ a+n → IsConstructibleEtaleModule Λ ((H i).obj X))
    (zero : IsZero ((F).obj X)) : IsZero X := by
  have sq := (shiftFunctor _ (m:ℤ)).map_isZero ((U).map_isZero zero)
  have zx : IsZero X.obj := (DerivedCategory.isZero_iff_forall_isZero_homology _).mpr
    fun i ↦ (normalizedVectorSquare_vanishes_iff k m ψ B o j jl sum unit X a n lo hi co i).mp ((H i).map_isZero sq)
  rw [IsZero.iff_id_eq_zero]
  apply DerivedCategory.Plus.ι.map_injective
  exact zx.eq_of_src _ _

include jl sum unit in
/-- A morphism of bounded constructible complexes is an isomorphism if its
normalized Fourier transform is. -/
theorem normalizedVector_reflectsIso {X Y : DerivedCategory.Plus (Sh)} (f : X ⟶ Y) (a : ℤ) (n : ℕ)
    [X.IsGE a] [Y.IsGE a] [X.IsLE (a+n)] [Y.IsLE (a+n)]
    (cx : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj X))
    (cy : ∀ q, IsConstructibleEtaleModule Λ ((H q).obj Y)) (hf : IsIso ((F).map f)) : IsIso f := by
  obtain ⟨Z,g,h,dist⟩ := distinguished_cocone_triangle f
  let T := Triangle.mk f g h
  have ex (i : ℤ) := (H 0).homologySequence_exact₃ T dist i (i+1) rfl
  have low : Z.IsGE (a-1) := (DerivedCategory.Plus.isGE_iff ..).mpr fun i l ↦
    (ex i).isZero_X₂ ((DerivedCategory.Plus.isZero_homology_of_isGE Y a i (by omega)).eq_of_src _ _)
      ((DerivedCategory.Plus.isZero_homology_of_isGE X a (i+1) (by omega)).eq_of_tgt _ _)
  have high : Z.IsLE ((a-1)+(n+1:ℕ)) := (DerivedCategory.Plus.isLE_iff ..).mpr fun i h ↦
    (ex i).isZero_X₂ ((DerivedCategory.Plus.isZero_homology_of_isLE Y (a+n) i (by push_cast at h; omega)).eq_of_src _ _)
      ((DerivedCategory.Plus.isZero_homology_of_isLE X (a+n) (i+1) (by push_cast at h; omega)).eq_of_tgt _ _)
  let P := IsConstructibleEtaleModule (X := (V)) Λ
  have : P.IsSerreClass := constructibleSerre Λ (V)
  have cz (q : ℤ) : P ((H q).obj Z) := P.prop_X₂_of_exact (ex q) (cy q) (cx (q+1))
  have : IsIso ((shiftFunctor _ (m:ℤ)).map ((U).map f)) := hf
  have : IsIso ((U).map f) := isIso_of_reflects_iso _ (shiftFunctor _ (m:ℤ))
  have zU : IsZero ((U).obj Z) := Triangle.isZero₃_of_isIso₁ _ ((U).map_distinguished _ dist) (inferInstanceAs (IsIso ((U).map f)))
  exact (Triangle.isZero₃_iff_isIso₁ T dist).mp (normalizedVector_detectsZero k m ψ B o j jl sum unit Z (a-1) (n+1)
    low high (fun q _ _ ↦ cz q) ((shiftFunctor _ (m:ℤ)).map_isZero zU))

end DimensionGrowth.Fourier
