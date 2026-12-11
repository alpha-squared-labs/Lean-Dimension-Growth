/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coefficients.ChangeOfScalars.EtaleAdicSpecialization
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleLisseSpecialization
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-! The cone of specialization on the stalks of the actual derived direct image.
For a proper pencil the geometric input of SGA 7 is vanishing of this
cone in a range. Its long exact sequence distinguishes the surjection
in the critical degree from the isomorphisms above that degree. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry HomologicalComplex
open CategoryTheory.Pretriangulated
open DimensionGrowth.EtaleCompactSections
namespace DimensionGrowth.EtaleSpecialization
set_option quotPrecheck false

variable {R : Type} [CommRing R] {S X : Scheme.{0}} {Φ Ψ : GrothendieckTopology.Point.{0} S.smallEtaleTopology}
  (u : Ψ ⟶ Φ)

variable (K : CochainComplex (Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) ℤ)

/-- Apply the map of geometric points termwise to an integral-degree complex. -/
def comparison : ((Φ.sheafFiber (A := ModuleCat.{0} R)).mapHomologicalComplex (.up ℤ)).obj K ⟶
    ((Ψ.sheafFiber (A := ModuleCat.{0} R)).mapHomologicalComplex (.up ℤ)).obj K :=
  (NatTrans.mapHomologicalComplex (u.sheafFiber (A := (ModuleCat.{0} R))) (.up ℤ)).app K

def comparisonCone : CochainComplex (ModuleCat.{0} R) ℤ := CochainComplex.mappingCone (comparison u K)

private def homologyArrow (i : ℤ) :
    Arrow.mk (homologyMap (comparison u K) i) ≅ Arrow.mk (u.sheafFiber.app (K.homology i)) := by
  let T := K.sc i
  refine Arrow.isoMk (T.mapHomologyIso (Φ.sheafFiber (A := ModuleCat.{0} R))) (T.mapHomologyIso (Ψ.sheafFiber (A := ModuleCat.{0} R))) ?_
  symm
  change ShortComplex.homologyMap (T.mapNatTrans u.sheafFiber) ≫ _ = _ ≫ _
  rw [ShortComplex.homologyMap_mapNatTrans,Category.assoc,Category.assoc,Iso.inv_hom_id,Category.comp_id]
  rfl

attribute [local instance] HasDerivedCategory.standard

private abbrev triangle : Triangle (DerivedCategory (ModuleCat.{0} R)) := DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle (comparison u K))

private def derivedArrow (i : ℤ) :
    Arrow.mk ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).map (triangle u K).mor₁) ≅
      Arrow.mk (u.sheafFiber.app (K.homology i)) :=
  Arrow.isoMk' ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).map (DerivedCategory.Q.map (comparison u K)))
    (homologyMap (comparison u K) i) ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i).app _)
    ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i).app _) (DerivedCategory.homologyFunctorFactors_hom_naturality _ _).symm ≪≫
      homologyArrow u K i

private theorem derivedCone_zero {i : ℤ} (z : IsZero ((comparisonCone u K).homology i)) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{0} R) i).obj (triangle u K).obj₃) :=
  z.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat.{0} R) i).app _)

/-- Vanishing in degree i gives surjectivity in degree i and injectivity in i+1. -/
theorem comparison_epi_mono {i : ℤ} (z : IsZero ((comparisonCone u K).homology i)) :
    Epi (u.sheafFiber.app (K.homology i)) ∧ Mono (u.sheafFiber.app (K.homology (i+1))) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished (comparison u K)
  have hz := derivedCone_zero u K z
  constructor
  · apply ((MorphismProperty.epimorphisms (ModuleCat.{0} R)).arrow_mk_iso_iff (derivedArrow u K i)).mp
    exact (DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT _).mpr (hz.eq_of_tgt _ _)
  · apply ((MorphismProperty.monomorphisms (ModuleCat.{0} R)).arrow_mk_iso_iff (derivedArrow u K (i+1))).mp
    exact (DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT i (i+1)).mpr (hz.eq_of_src _ _)

/-- The cone has zero cohomology when the two adjacent cohomology
sheaves are locally constant. The local trivializations may differ. -/
theorem comparisonCone_zero_of_lisse (i : ℤ) {P Q : ObjectProperty (ModuleCat.{0} R)}
    (hi : (K.homology i).IsLocallyConstantIn _ P) (hj : (K.homology (i+1)).IsLocallyConstantIn _ Q) :
    IsZero ((comparisonCone u K).homology i) := by
  have hT := DerivedCategory.mappingCone_triangle_distinguished (comparison u K)
  have := lisse_specialization_isIso u hi
  have := lisse_specialization_isIso u hj
  have epi := ((MorphismProperty.epimorphisms (ModuleCat R)).arrow_mk_iso_iff (derivedArrow u K i)).mpr
    (inferInstanceAs (Epi (u.sheafFiber.app (K.homology i))))
  have mono := ((MorphismProperty.monomorphisms (ModuleCat R)).arrow_mk_iso_iff (derivedArrow u K (i+1))).mpr
    (inferInstanceAs (Mono (u.sheafFiber.app (K.homology (i+1)))))
  have z := (DerivedCategory.HomologySequence.exact₃ _ hT i (i+1)).isZero_X₂
    ((DerivedCategory.HomologySequence.epi_homologyMap_mor₁_iff _ hT i).mp epi)
    ((DerivedCategory.HomologySequence.mono_homologyMap_mor₁_iff _ hT i (i+1)).mp mono)
  exact z.of_iso ((DerivedCategory.homologyFunctorFactors (ModuleCat R) i).app _).symm

variable (f : X ⟶ S) (T : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
local notation "fstar" => (etaleBaseChange f).sheafPushforwardContinuous (ModuleCat.{0} R) S.smallEtaleTopology X.smallEtaleTopology

/-- Compute Rf_* using one injective resolution in all degrees. -/
def directImageComplex : CochainComplex (Sheaf S.smallEtaleTopology (ModuleCat.{0} R)) ℤ :=
  (((fstar).mapHomologicalComplex _).obj (InjectiveResolution.of T).cocomplex).extend ComplexShape.embeddingUpNat

def directImageHomology (i : ℕ) : (((fstar).rightDerived i).obj T) ≅ (directImageComplex f T).homology i :=
  (InjectiveResolution.of T).isoRightDerivedObj fstar i ≪≫
    (HomologicalComplex.extendHomologyIso _ ComplexShape.embeddingUpNat (j:=i) rfl).symm

private def directImageArrow (i : ℕ) :
    Arrow.mk (u.sheafFiber.app (((fstar).rightDerived i).obj T)) ≅
      Arrow.mk (u.sheafFiber.app ((directImageComplex f T).homology i)) :=
  Arrow.isoMk ((Φ.sheafFiber (A := ModuleCat.{0} R)).mapIso (directImageHomology f T i)) ((Ψ.sheafFiber (A := ModuleCat.{0} R)).mapIso (directImageHomology f T i))
    (u.sheafFiber.naturality (directImageHomology f T i).hom)

/-- For the same higher direct images, a high-degree cone vanishing
bound gives the two separate assertions of SGA 7 I, Exp. I, Cor. 4.3. -/
theorem directImage_range_of_cone_vanishing (b : ℕ)
    (vanish : ∀ i : ℕ, b ≤ i → IsZero ((comparisonCone u (directImageComplex f T)).homology i)) :
    ∀ i : ℕ, b ≤ i → Epi (u.sheafFiber.app (((fstar).rightDerived i).obj T)) ∧
      (b < i → IsIso (u.sheafFiber.app (((fstar).rightDerived i).obj T))) := by
  intro i hi
  have epi := ((MorphismProperty.epimorphisms (ModuleCat.{0} R)).arrow_mk_iso_iff (directImageArrow u f T i)).mpr
    (comparison_epi_mono u _ (vanish _ hi)).1
  refine ⟨epi,fun lt ↦ ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
  have mono := (comparison_epi_mono u _ (vanish j (by omega))).2
  have := ((MorphismProperty.monomorphisms (ModuleCat.{0} R)).arrow_mk_iso_iff (directImageArrow u f T (j+1))).mpr mono
  exact isIso_of_mono_of_epi _

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- The specialization range with rational coefficients follows from the
finite-level vanishing-cycle bound and finiteness of the critical special
stalks. All maps come from the original higher direct image tower. -/
theorem rational_directImage_range_of_cone_vanishing (b : ℕ)
    (finite : ∀ n, Finite (Φ.sheafFiber.obj ((directImageTower ℓ f b).obj n) : ModuleCat.{0} ℤ_[ℓ]))
    (vanish : ∀ (n : ℕᵒᵖ) (i : ℕ), b ≤ i → IsZero ((comparisonCone u (directImageComplex f
      ((constantSheaf X.smallEtaleTopology _).obj ((coefficientTower ℓ).obj n)))).homology i)) :
    Function.Surjective (rationalStalkMap ℓ (directImageTower ℓ f b) u) ∧
      ∀ i : ℕ, b < i → IsIso (rationalStalkMap ℓ (directImageTower ℓ f i) u) := by
  have range (n : ℕᵒᵖ) := directImage_range_of_cone_vanishing u f _ b (vanish n)
  constructor
  · exact rationalStalkMap_surjective ℓ _ u fun n ↦ (ModuleCat.epi_iff_surjective _).mp
      (range n b le_rfl).1
  · exact fun i hi ↦ rationalStalkMap_isIso ℓ _ u fun n ↦ (range n i hi.le).2 hi

end DimensionGrowth.EtaleSpecialization
