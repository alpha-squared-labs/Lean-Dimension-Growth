/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Construction.KatzPencilConstantQuotient
public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperPencilCutoff

/-! Stalk criteria for the two constant targets of the proper pencil
Leray argument. The coefficient module is the finite fibre on the open. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleLinearHom BettiPhaseGraph EllipticArtinSchreier ProjectivePencil
open ArtinSchreierTwist.FiniteCoefficients Stacks.ArtinSchreier MonoidalCategory
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Target
variable {A : Type} [CommRing A] {S X U : Scheme.{0}} (g : X ⟶ S) [IsIntegral X] [IsNormal X]
  (u : U ⟶ X) [IsOpenImmersion u] [Nonempty U] (F : EtaleModules.{0,0} A X)
  (M : ModuleCat.{1} A) [fin : Module.Finite A M]
  (e : (etaleModuleInverseImage.{0,0} A u).obj F ≅ (constantSheaf U.smallEtaleTopology (ModuleCat.{1} A)).obj M)
local notation "C" Z:arg => (constantSheaf (Scheme.smallEtaleTopology Z) (ModuleCat.{1} A)).obj M
local notation "pb" i:arg => etaleModuleInverseImage.{0,0} A i
local notation "geo" x:arg => Scheme.pointSmallEtale (x : GeometricPoint X).hom
local notation "pr" => (etaleModuleInverseImageConstantIso.{0,0} A g).app M
local notation "m" => constantQuotientMap u F M e

include e fin in
theorem criticalRow_constantTarget
    (pts : ∀ x : GeometricPoint X, ∃ (s : GeometricPoint U) (a : Scheme.pointSmallEtale (s.hom ≫ u) ⟶ geo x), Epi (a.sheafFiber.app F)) :
    ∃ (G : EtaleModules.{0,0} A S) (v : F ⟶ (pb g).obj G), IsConstructibleEtaleModule A G ∧
      Epi v ∧ IsIso ((etaleModuleRestriction.{0,0} A u).map v) := by
  have h := constantQuotientMap_epi u F M e pts
  have h' := constantQuotientMap_open u F M e
  refine ⟨C S,(m) ≫ (pr).inv,isConstructibleEtaleModule_constantSheaf A S M,inferInstance,?_⟩
  apply (NatIso.isIso_map_iff (etaleModuleInverseImageRestrictionIso A u) _).mp
  rw [Functor.map_comp]
  infer_instance

include e fin in
theorem highRow_constantTarget
    (pts : ∀ x : GeometricPoint X, ∃ (s : GeometricPoint U) (a : Scheme.pointSmallEtale (s.hom ≫ u) ⟶ geo x), IsIso (a.sheafFiber.app F)) :
    ∃ G : EtaleModules.{0,0} A S, IsConstructibleEtaleModule A G ∧ Nonempty (F ≅ (pb g).obj G) := by
  have := constantQuotientMap_isIso u F M e pts
  exact ⟨C S,isConstructibleEtaleModule_constantSheaf A S M,⟨asIso (m) ≪≫ (pr).symm⟩⟩
end Target

variable {k K : Type} [Field k] [Fintype k] [Field K] [Algebra k K] {X U : Scheme.{0}}
    (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (B : BigEtaleSite.{0})
    (o : (finiteEtaleFiberFunctor (affineLineOrigin k)).obj (cover k (Polynomial k) Polynomial.X))
    (f : X ⟶ Spec (.of (Polynomial K))) (L : CompactificationOf (Over.mk (Spec.algebraMap K (Polynomial K))))
    (u : U ⟶ Spec (.of (Polynomial K))) [IsOpenImmersion u] [Nonempty U] (m c : ℕ)
local notation "line" => Spec (.of (Polynomial K))
local notation "g" => Spec.algebraMap K (Polynomial K)
local notation "Aₘ" => characterOrderLevel ι ψ m
local notation "N" => (etaleModuleInverseImage.{0,0} (Aₘ)
  (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap k K))))).obj
  (affineLineArtinSchreierSheaf k (Aₘ) (orderTraceCharacterLevel ι ψ k m) B o)
local notation "row" q:arg => properCoefficientRow f (Aₘ) q
local notation "pt" x:arg => Scheme.pointSmallEtale (x : GeometricPoint (line)).hom

/-- On the affine parameter line it suffices to trivialize the actual
higher direct images on the open, and test their specialization maps. -/
theorem properPencilRowConditions_of_stalks
    (top : ∀ q : ℕ, q+1 = c → IsZero ((DerivedCategory.Plus.homologyFunctor _ 2).obj
      ((derivedLowerShriek.{0,0} (g) L (Aₘ)).obj ((DerivedCategory.Plus.singleFunctor _ 0).obj ((row q) ⊗ (N)))) ))
    (triv : ∀ q : ℕ, c ≤ q → ∃ M : ModuleCat.{1} (Aₘ), Module.Finite (Aₘ) M ∧
      Nonempty ((etaleModuleInverseImage.{0,0} (Aₘ) u).obj (row q) ≅
        (constantSheaf U.smallEtaleTopology (ModuleCat.{1} (Aₘ))).obj M))
    (crit : ∀ x : GeometricPoint (line), ∃ (s : GeometricPoint U) (a : Scheme.pointSmallEtale (s.hom ≫ u) ⟶ pt x),
      Epi (a.sheafFiber.app (row c)))
    (high : ∀ q : ℕ, c < q → ∀ x : GeometricPoint (line), ∃ (s : GeometricPoint U)
      (a : Scheme.pointSmallEtale (s.hom ≫ u) ⟶ pt x), IsIso (a.sheafFiber.app (row q))) :
    ProperPencilRowConditions ι ψ B o f L u m c := by
  have : IsNormal (line) := isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed (Polynomial K))
  refine ⟨top,?_,?_⟩
  · obtain ⟨M,fin,⟨t⟩⟩ := triv c le_rfl
    exact criticalRow_constantTarget (g) u _ M t crit
  · intro q hq
    obtain ⟨M,fin,⟨t⟩⟩ := triv q hq.le
    exact highRow_constantTarget (g) u _ M t (high q hq)

private theorem zeroRingSheaf {A : Type} [CommRing A] [Subsingleton A] {Y : Scheme.{0}}
    (T : EtaleModules.{0,0} A Y) : IsZero T := by
  rw [IsZero.iff_id_eq_zero]
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  exact (Module.subsingleton A (T.obj.obj V)).elim _ _

omit [Nonempty U] in
/-- Precision zero in the inverse system has the zero coefficient ring.
It needs no open trivialization or geometric specialization hypothesis. -/
theorem properPencilRowConditions_zero :
    ProperPencilRowConditions ι ψ B o f L u 0 c := by
  let A := characterOrderLevel ι ψ 0
  have : Subsingleton A := Ideal.Quotient.subsingleton_iff.mpr (by simp)
  let G := (constantSheaf (Spec (.of K)).smallEtaleTopology (ModuleCat.{1} A)).obj
    (ModuleCat.of A (ULift.{1} A))
  have fin : Module.Finite A (ULift.{1} A) := Module.Finite.equiv (ULift.moduleEquiv (R := A)).symm
  have ct : IsConstructibleEtaleModule A G := isConstructibleEtaleModule_constantSheaf A _ _
  refine ⟨fun _ _ ↦ zeroRingSheaf (A := A) _,?_,?_⟩
  · let v : properCoefficientRow f A c ⟶ (etaleModuleInverseImage.{0,0} A (g)).obj G := 0
    have iso := (zeroRingSheaf (A := A) _).isIso (zeroRingSheaf (A := A) _) v
    exact ⟨G,v,ct,inferInstance,inferInstance⟩
  · exact fun _ _ ↦ ⟨G,ct,⟨(zeroRingSheaf (A := A) _).iso (zeroRingSheaf (A := A) _)⟩⟩

end DimensionGrowth.Katz
