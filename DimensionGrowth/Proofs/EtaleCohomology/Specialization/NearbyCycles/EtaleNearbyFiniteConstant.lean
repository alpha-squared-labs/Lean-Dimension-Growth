/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyLocalAcyclicity
public import DimensionGrowth.Proofs.EtaleCohomology.Specialization.NearbyCycles.EtaleNearbyConstantUnit
public import DimensionGrowth.Proofs.EtaleCohomology.Geometry.AffineFamilies.EtaleGeometricStalkExtension
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.DerivedCohomology.EtaleClopenSections
public import DimensionGrowth.Proofs.EtaleCohomology.Sites.Stalks.EtaleOpenLocalization

/-! Finite constant coefficients in the regular-locus step of SGA 7 I and
Katz, Theorem 13. Local acyclicity determines the size of ordinary sections.
The actual specialization is injective on constant germs in the closure of
the member. Together these identify its degree-zero map as an isomorphism. -/
public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
namespace DimensionGrowth.EtaleNearbyCycles
open EtaleCompactSections EtaleBaseChange EtaleSiteComparison Stacks.EtaleCohomology
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] HasDerivedCategory.standard
variable {R : Type} [CommRing R] {U X Z T : Scheme.{0}}
local notation "M" => ModuleCat.{0} R
local notation "Ab₁" => AddCommGrpCat.{1}
local notation "liftAb" V:arg => sheafCompose (Scheme.smallEtaleTopology V) AddCommGrpCat.uliftFunctor.{1,0}

private def nearbyZeroPush (j : U ⟶ X) (i : Z ⟶ X) (F : Sheaf X.smallEtaleTopology (ModuleCat.{0} R))
    {Ω : Type} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ Z) :
    (Scheme.pointSmallEtale z).sheafFiber.obj ((nearby j i F).homology 0) ≅
      (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.obj ((push j R).obj ((arithmeticPullback j M).obj F)) :=
  (Scheme.pointSmallEtale z).sheafFiber.mapIso (nearbyCohomology j i F 0) ≪≫
    (arithmeticPullbackStalk i M z).app _ ≪≫
      (Scheme.pointSmallEtale (z ≫ i)).sheafFiber.mapIso ((push j R).rightDerivedZeroIsoSelf.app _)

variable (B : BigEtaleSite.{0}) (hX : B.Contains X) (hT : B.Contains T) (f : X ⟶ T)
  (i : Z ⟶ X) (z : GeometricPoint Z) (t : GeometricPoint (strictHenselization B T hT ((z.map i).map f)))
  (v : U ⟶ t.source) (j : U ⟶ X) [QuasiCompact j] [QuasiSeparated j]
  (sq : IsPullback v j (t.hom ≫ strictHenselizationToBase B T hT ((z.map i).map f)) f)
  [Mono (strictHenselizationToBase B T hT ((z.map i).map f))]
  (N : ModuleCat.{0} R) [Finite N]
local notation "constN" => (constantSheaf X.smallEtaleTopology M).obj N
local notation "bigN" => AddCommGrpCat.uliftFunctor.{1,0}.obj ((forget₂ M AddCommGrpCat.{0}).obj N)
local notation "abN" => (liftAb X).obj (underlyingAbelian (constN))
local notation "xpt" => z.map i
local notation "spt" => Scheme.pointSmallEtale (z.hom ≫ i)
local notation "milnor" => vanishingCyclesFibre B hX hT f (xpt) t
local notation "projM" => vanishingCyclesFibreToSource B hX hT f (xpt) t

private def constantLiftedSheaf :
    (abN) ≅ (constantSheaf X.smallEtaleTopology Ab₁).obj (bigN) := by
  have := (smallEtaleCoefficientLiftProperties X).1
  exact (liftAb X).mapIso (constantUnderlyingAbelian (X := X) N) ≪≫
    (constantCommuteCompose X.smallEtaleTopology AddCommGrpCat.uliftFunctor.{1,0}).app _

include sq in
/-- For any finite constant module, the local acyclicity of its lifted abelian
sheaf on the specified family kills the original module vanishing stalk at
the point in every degree. -/
theorem vanishingStalk_zero_of_finiteConstant_localAcyclicity
    (acyclic : IsLocallyAcyclicAt B hX hT f ((DerivedCategory.singleFunctor _ 0).obj (abN)) (xpt))
    (q : ℤ) : IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((vanishing j i (constN)).homology q)) := by
  let m := vanishingFibreToMember B hX hT f (xpt) t v j sq
  let e := nearbyVanishingFibreOverIso B hX hT f (xpt) t v j sq
  have eq : m ≫ j = (projM) := vanishingFibreToMember_comp B hX hT f (xpt) t v j sq
  let γ := (sheafSections (milnor).smallEtaleTopology M).obj (op (baseObject (milnor)))
  let A := ((spt).sheafFiber (A := M)).obj (constN)
  let J := (push j R).obj ((arithmeticPullback j M).obj (constN))
  let D := ((spt).sheafFiber (A := M)).obj J
  let a : A ⟶ D := (spt).sheafFiber.map
    (((etaleBaseChange j).sheafAdjunctionContinuous M X.smallEtaleTopology U.smallEtaleTopology).unit.app (constN))
  let left : A ≃ N := ((spt).sheafFiberConstantSheafIso N).toLinearEquiv.toEquiv
  let small := nearbyZeroPush j i (constN) z.hom
  let ab := nearbyStalk_modelAbelianCohomology j i (constN) z.hom m e 0
  rw [eq] at ab
  let c := milnorZeroIso_of_locallyAcyclicAt B hX hT f (xpt) t (abN) acyclic ≪≫
    (smallEtaleStalkAb (xpt).hom).mapIso (constantLiftedSheaf (X := X) N) ≪≫
    (spt).sheafFiberConstantSheafIso (bigN)
  let right : D ≃ N := small.symm.toLinearEquiv.toEquiv.trans
    (ab.toEquiv.trans (c.addCommGroupIsoToAddEquiv.toEquiv.trans Equiv.ulift))
  have : Finite A := Finite.of_equiv N left.symm
  have inj : Function.Injective a := by
    by_cases h : Nonempty (milnor)
    · have near := mem_closure_member_of_milnorPoint B hX hT f (xpt) t v j sq h.some
      exact (ModuleCat.mono_iff_injective _).mp (constantUnit_stalk_mono j (z.hom ≫ i) N near)
    · have empty : IsEmpty (milnor) := not_nonempty_iff.mp h
      let G := (arithmeticPullback (m ≫ j) M).obj (constN)
      let sec := small.symm ≪≫ nearbyStalk_modelCohomology j i (constN) z.hom m e 0 ≪≫ γ.rightDerivedZeroIsoSelf.app G
      have : Subsingleton (γ.obj G) := emptySections_subsingleton G _ empty
      have : Subsingleton D := sec.toLinearEquiv.injective.subsingleton
      have : Subsingleton A := (left.trans right.symm).injective.subsingleton
      exact fun _ _ _ ↦ Subsingleton.elim _ _
  have iso : IsIso a := (ConcreteCategory.isIso_iff_bijective _).mpr
    ⟨inj,(Finite.injective_iff_surjective_of_equiv (left.trans right.symm)).mp inj⟩
  exact vanishingStalk_zero_of_degreeZero_and_positive j i (constN) z.hom
    (((MorphismProperty.isomorphisms M).arrow_mk_iso_iff (specializationZeroStalkArrow j i (constN) z.hom)).mpr iso)
    (fun n pos ↦ nearbyStalk_positive_zero_of_locallyAcyclicAt B hX hT f i z t v j sq (constN) acyclic n pos) q

section Residues
variable (n : ℕ) [NeZero n]
local notation "Λ" => ZMod n
local notation "Λₘ" => ModuleCat.of Λ Λ
local notation "coeffZ" => (constantSheaf X.smallEtaleTopology (ModuleCat.{0} Λ)).obj (Λₘ)

include sq in
/-- A finite coefficient module with cyclic additive group is measured by
the same local acyclicity test, over its original scalar ring. -/
theorem vanishingStalk_zero_of_cyclic_localAcyclicity (e : N ≃+ ZMod n)
    (acyclic : IsLocallyAcyclicAt B hX hT f (smallEtaleConstantZModComplex X n) (xpt))
    (q : ℤ) : IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((vanishing j i (constN)).homology q)) := by
  apply vanishingStalk_zero_of_finiteConstant_localAcyclicity B hX hT f i z t v j sq N _ q
  intro u
  let a := vanishingCyclesFibreMap B hX hT f (xpt) u
  let t₀ : (forget₂ M AddCommGrpCat.{0}).obj N ≅ AddCommGrpCat.of (ZMod n) := e.toAddCommGrpIso
  let b := constantLiftedSheaf (X := X) N ≪≫
    (constantSheaf X.smallEtaleTopology Ab₁).mapIso
      (AddCommGrpCat.uliftFunctor.{1,0}.mapIso t₀)
  exact (NatTrans.isIso_app_iff_of_iso a ((DerivedCategory.singleFunctor _ 0).mapIso b)).mpr (acyclic u)

include sq in
/-- The coefficient complex in Stacks 0GJP for an invertible integer n
is precisely the lift of the project constant module of residues. -/
theorem vanishingStalk_zero_of_zmod_localAcyclicity
    (acyclic : IsLocallyAcyclicAt B hX hT f (smallEtaleConstantZModComplex X n) (xpt))
    (q : ℤ) : IsZero ((Scheme.pointSmallEtale z.hom).sheafFiber.obj ((vanishing j i (coeffZ)).homology q)) :=
  vanishingStalk_zero_of_cyclic_localAcyclicity B hX hT f i z t v j sq (Λₘ) n (AddEquiv.refl _) acyclic q
end Residues

end DimensionGrowth.EtaleNearbyCycles
