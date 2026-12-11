/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.Coverings.GaloisActions.EtaleGaloisCechGroupCoordinates
public import TauCeti.Algebra.Homology.HomologicalComplex.Basic

/-! The Čech complex of the unit sheaf on a finite Galois field cover is
the homogeneous group cochain complex in all degrees. -/

@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory
namespace DimensionGrowth.EtaleField
open EtaleCompactSections
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
local notation "S" => Spec (CommRingCat.of K)
local notation "T" => galoisObject K L
local notation "G" => L ≃ₐ[K] L
local notation "A" => Rep.ofMulDistribMulAction (L ≃ₐ[K] L) Lˣ
local notation "F" => (etaleUnits S).obj
local notation "C" => (cechComplexFunctor (fun _ : Unit ↦ T)).obj F
local notation "P" => Rep.standardComplex ℤ (L ≃ₐ[K] L)
local notation "Y" => (P).linearYonedaObj ℤ A
local notation "E" => forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}

set_option maxHeartbeats 600000 in
/-- Each Čech face deletes the indicated homogeneous coordinate. -/
theorem galoisCechValue_d (n : ℕ) (z : (C).X n) (g : Fin (n+2) → G) :
    galoisCechValue K L (n+1) g ((C).d n (n+1) z) =
      ∑ i : Fin (n+2), (-1 : ℤ) ^ i.val • galoisCechValue K L n (g ∘ i.succAbove) z := by
  let a : Fin (n+2) → Unit := fun _ ↦ ()
  let X := (F).obj (op (∏ᶜ fun _ : Fin (n+2) ↦ T))
  let ev : ((C).X n ⟶ X) →+ A :=
    (unitsOnCover K L).toAddMonoidHom.comp <| ((F).map (galoisCechSheet K L g).op).hom.comp <|
      (AddMonoidHom.eval z).comp AddCommGrpCat.homAddEquiv.toAddMonoidHom
  have eq := congrArg ev (cechComplexFunctor_obj_d_comp_π (fun _ : Unit ↦ T) (F) n a)
  rw [map_sum] at eq
  refine eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [map_zsmul]
  apply congrArg (_ • ·)
  let q : (∏ᶜ fun _ : Fin (n+2) ↦ T) ⟶ ∏ᶜ fun _ : Fin (n+1) ↦ T :=
    Pi.lift fun j ↦ Pi.π (fun _ : Fin (n+2) ↦ T) (i.succAbove j)
  change unitsOnCover K L ((F).map (galoisCechSheet K L g).op
    ((F).map q.op ((galoisCechComponent K L n).hom z))) = _
  rw [← Functor.map_comp_apply,← op_comp]
  have face : galoisCechSheet K L g ≫ q =
      galoisCechSheet K L (g ∘ i.succAbove) := by
    apply Pi.hom_ext
    intro j
    simp only [q,Category.assoc,Pi.lift_comp_π,galoisCechSheet,Function.comp_apply]
  rw [face]
  rfl

/-- Simultaneous comparison, including the differentials of both complexes. -/
def galoisCechStandardIso : C ≅ ((E).mapHomologicalComplex _).obj (Y) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ (galoisCechStandardEquiv K L n).toAddCommGrpIso) ?_
  rintro n m (h : n+1 = m)
  subst m
  symm
  apply ConcreteCategory.hom_ext
  intro z
  apply galoisStandard_ext K L
  intro g
  change (galoisCechStandardEquiv K L (n+1) ((C).d n (n+1) z)).hom _ =
    (galoisCechStandardEquiv K L n z).hom (((P).d (n+1) n).hom (.single g 1))
  rw [galoisCechStandardEquiv_single,galoisCechValue_d,Rep.standardComplex.d_apply,
      Rep.standardComplex.d_of,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let t := g ∘ i.succAbove
  rw [← galoisCechStandardEquiv_single K L n z t,← map_zsmul]
  apply congrArg (galoisCechStandardEquiv K L n z).hom
  change ((-1 : ℤ)^i.val) • (MonoidAlgebra.single t (1 : ℤ) : MonoidAlgebra ℤ (Fin (n+1) → G)) =
    MonoidAlgebra.single t ((-1 : ℤ)^i.val)
  rw [MonoidAlgebra.smul_single,smul_eq_mul,mul_one]

/-- Inhomogeneous group coordinates use the usual prefix products
`(1, g₁, g₁g₂, …)` under the bar-to-standard resolution isomorphism. -/
def galoisCechInhomogeneousIso :
    C ≅ ((E).mapHomologicalComplex _).obj (groupCohomology.inhomogeneousCochains A) := by
  let H : (ChainComplex (Rep ℤ (L ≃ₐ[K] L)) ℕ)ᵒᵖ ⥤ CochainComplex (ModuleCat ℤ) ℕ :=
    (((linearYoneda ℤ (Rep ℤ (L ≃ₐ[K] L))).obj A).rightOp.mapHomologicalComplex _).op ⋙
      HomologicalComplex.unopFunctor _ _
  exact galoisCechStandardIso K L ≪≫ ((E).mapHomologicalComplex _).mapIso
    ((H.mapIso (Rep.barComplex.isoStandardComplex ℤ (L ≃ₐ[K] L)).op) ≪≫
      (groupCohomology.inhomogeneousCochainsIso A).symm)

/-- Čech cohomology agrees with the ordinary finite group cohomology of units in all degrees. -/
def galoisUnitCechHomologyIso (n : ℕ) : (C).homology n ≅ (E).obj (groupCohomology A n) :=
  (HomologicalComplex.homologyFunctor _ _ n).mapIso (galoisCechInhomogeneousIso K L) ≪≫
    ((E).mapHomologicalComplexCompHomologyFunctorIso _ n).app (groupCohomology.inhomogeneousCochains A)

/-- The actual one-chart étale Čech complex is exact in every degree where
the finite Galois group cohomology of field units vanishes. -/
theorem galoisUnitCech_exactAt_of_groupCohomology (n : ℕ)
    (h : IsZero (groupCohomology A n)) : (C).ExactAt n := by
  have ex := ((groupCohomology.inhomogeneousCochains A).exactAt_iff_isZero_homology n).mpr h
  exact (exactAt_iff_of_quasiIsoAt (galoisCechInhomogeneousIso K L).hom n).mpr (ex.map E)

end DimensionGrowth.EtaleField
