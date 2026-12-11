/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.Fourier.GeometricModels.AffineSpaces.FourierAffineSpaceBoundaryDimension

/-! Ordinary cohomology with a fixed annihilator on the actual small étale
site. In characteristic different from two the Fourier coefficient levels
have exponent a power of two. They only require testing exponent two on a
single affine space in each boundary dimension. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace DimensionGrowth
open EtaleCompactSections Stacks.EtaleCohomology
open scoped EtaleCompactSections.BoundaryCoefficients
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
local notation "Ab" => AddCommGrpCat.{1}

/-- Above degree d, ordinary étale cohomology vanishes for every abelian
sheaf killed by m on the given scheme. -/
def FourierAnnihilatorBound (X : Scheme.{0}) (m d : ℕ) : Prop :=
  ∀ (F : Sheaf X.smallEtaleTopology Ab), m • 𝟙 F = 0 →
    ∀ q, d < q → Subsingleton (Sheaf.H.{1} F q)

/-- Bounds for exponents a and b give the same degree bound for exponent
ab, using the kernel of multiplication by a and its quotient. -/
theorem FourierAnnihilatorBound.mul {X : Scheme.{0}} {a b d : ℕ}
    (ha : FourierAnnihilatorBound X a d) (hb : FourierAnnihilatorBound X b d) :
    FourierAnnihilatorBound X (a*b) d := by
  intro F ann q high
  let φ := a • 𝟙 F
  let i := kernel.ι φ
  let p := cokernel.π i
  let L := ShortComplex.mk i p (cokernel.condition i)
  have seq : L.ShortExact := {
    exact := ShortComplex.exact_of_g_is_cokernel L (cokernelIsCokernel i)
    mono_f := inferInstanceAs (Mono (kernel.ι φ))
    epi_g := inferInstanceAs (Epi (cokernel.π i)) }
  have left : a • 𝟙 (kernel φ) = 0 := by
    rw [← cancel_mono i,zero_comp,Preadditive.nsmul_comp,Category.id_comp,
      ← Category.comp_id i,← Preadditive.comp_nsmul]
    exact kernel.condition φ
  have fac : (b • 𝟙 F) ≫ φ = 0 := by
    simp only [φ,Preadditive.nsmul_comp,Category.id_comp,smul_smul,Nat.mul_comm b a,ann]
  have right : b • 𝟙 (cokernel i) = 0 := by
    rw [← cancel_epi p,comp_zero,Preadditive.comp_nsmul,Category.comp_id,
      ← Category.id_comp p,← Preadditive.nsmul_comp]
    rw [← kernel.lift_ι φ (b • 𝟙 F) fac,Category.assoc]
    change kernel.lift φ _ fac ≫ (i ≫ cokernel.π i) = 0
    rw [cokernel.condition,comp_zero]
  have h₁ : Subsingleton (Sheaf.H.{1} L.X₁ q) := ha _ left q high
  have h₃ : Subsingleton (Sheaf.H.{1} L.X₃ q) := hb _ right q high
  apply subsingleton_of_forall_eq 0
  intro x
  obtain ⟨y,hy⟩ := Sheaf.H.longSequence_exact₂ seq x (h₃.elim _ 0)
  rw [← hy,h₁.elim y 0,map_zero]

/-- A fixed exponent suffices for all its powers at the same dimension. -/
theorem FourierAnnihilatorBound.pow {X : Scheme.{0}} {m d : ℕ}
    (bound : FourierAnnihilatorBound X m d) (a : ℕ) : FourierAnnihilatorBound X (m^a) d := by
  induction a with
  | zero =>
    intro F ann q _
    let Z : IsZero F := (IsZero.iff_id_eq_zero F).mpr (by simpa using ann)
    exact AddCommGrpCat.subsingleton_of_isZero ((Abelian.extFunctorObj.{1} _ q).map_isZero Z)
  | succ a ih => simpa only [pow_succ] using ih.mul bound

/-- A finite map transfers the bound with the original annihilator. -/
theorem FourierAnnihilatorBound.finite {X Y : Scheme.{0}} (f : Y ⟶ X) [IsFinite f]
    {m d : ℕ} (bound : FourierAnnihilatorBound X m d) : FourierAnnihilatorBound Y m d := by
  intro F ann q high
  let D := (etaleBaseChange f).sheafPushforwardContinuous Ab X.smallEtaleTopology Y.smallEtaleTopology
  have : D.Additive := ⟨rfl⟩
  have z := bound (D.obj F) (coefficientAnnihilator_map D ann) q high
  exact (fourierFiniteProjection_cohomology f F q).toEquiv.subsingleton_congr.mp z

/-- Noether normalization gives the bound for arbitrary affine finite-type
schemes of dimension at most d from the one standard affine d-space. -/
theorem fourierAffineAnnihilatorBound_of_oneSpace {K : Type} [Field K] (m d : ℕ)
    (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) K))) m d)
    {Y : Scheme.{0}} [IsAffine Y] (f : Y ⟶ Spec (.of K)) [LocallyOfFiniteType f]
    (dim : topologicalKrullDim Y ≤ d) : FourierAnnihilatorBound Y m d := by
  obtain ⟨i,le,π,fin,_⟩ := EtaleNearbyCycles.finiteProjection_to_affineSpace f d dim
  let φ := (MvPolynomial.killCompl (R := K) (Fin.castLE_injective le)).toRingHom
  let j := Spec.map (CommRingCat.ofHom φ)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ fun P ↦
    ⟨MvPolynomial.rename (Fin.castLE le) P,MvPolynomial.killCompl_rename_app _ P⟩
  exact (space.finite j).finite π

/-- A bound for m on standard affine d-space implies the ordinary bound
2d for exponent m^a on all qcqs finite-type schemes of dimension at most d. -/
theorem fourierAnnihilatorBound_of_oneAffineSpace {K : Type} [Field K] (m d : ℕ)
    (space : FourierAnnihilatorBound (Spec (.of (MvPolynomial (Fin d) K))) m d)
    {X : Scheme.{0}} [CompactSpace X] [QuasiSeparatedSpace X] (f : X ⟶ Spec (.of K))
    [LocallyOfFiniteType f] (dim : topologicalKrullDim X ≤ d) (a : ℕ) :
    FourierAnnihilatorBound X (m^a) (2*d) := by
  apply FourierAnnihilatorBound.pow _ a
  intro F ann q high
  apply fourierEtaleCohomology_zero_of_zariskiAffineSections X d d _ F _ q (by omega)
  · intro G n hn
    have : SpectralSpace X := {}
    let J := Opens.grothendieckTopology X
    let : HasSheafify J Ab := GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall.{1,0,0} J
    have : EnoughInjectives (Sheaf J Ab) := (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{1} J Ab).enoughInjectives
    let : HasExt.{1} (Sheaf J Ab) := hasExt_of_enoughInjectives.{1} _
    exact fourierZariskiCohomology_zero_of_dimension X d G n dim hn
  intro U aff i hi
  have : IsAffine U.toScheme := aff
  let G := etaleRestriction.{0,0} U.ι
  have : G.Additive := G.additive_of_preserves_binary_products
  have z := fourierAffineAnnihilatorBound_of_oneSpace m d space (U.ι ≫ f)
    (U.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans dim) (G.obj F)
    (coefficientAnnihilator_map G ann) i hi
  exact (AddCommGrpCat.isZero_iff_subsingleton.mpr z).of_iso (fourierZariskiAffineSectionsIsoH X U F i)

end DimensionGrowth
