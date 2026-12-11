/-
Copyright (c) 2026 Alpha Squared Labs. All rights reserved.
Released under Apache 2.0 license as described in LICENSE.
Authors: Alpha Squared Labs, Codex
-/
module

public import DimensionGrowth.Proofs.EtaleCohomology.PencilFamilies.Specialization.KatzProperChartOpen
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.SmoothBaseChange.FirstVanishing.ConstantAbelianSections

/-! On an irreducible open of the pencil, a finite constant cyclic row
at precision m gives a finite constant row over the full character order
at that precision. The same open works for both coefficient rings. -/
@[expose] public noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite Stacks.EtaleCohomology
namespace DimensionGrowth.Katz
open EtaleCompactSections EtaleSpecialization ProjectivePencil BettiPhaseGraph EllipticArtinSchreier
attribute [local instance] HasDerivedCategory.standard moduleCat_hasLimitsOfSize
  Sheaf.monoidalCategory isMonoidal_W_etaleModules
set_option quotPrecheck false
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- A finite constant underlying abelian sheaf on an irreducible scheme
is constant as a module sheaf, with its module of global sections. -/
theorem finiteConstantModule_of_underlying {U : Scheme.{0}} [IrreducibleSpace U]
    (R : Type) [CommRing R] (F : EtaleModules.{0,0} R U) (G : AddCommGrpCat.{1}) [Finite G]
    (e : (etaleModuleForgetAb.{0,0} R U).obj F ≅ (constantSheaf U.smallEtaleTopology AddCommGrpCat.{1}).obj G) :
    ∃ V : ModuleCat.{1} R, Module.Finite R V ∧ Nonempty (F ≅ (constantSheaf U.smallEtaleTopology _).obj V) := by
  let T := Scheme.Etale.mk (𝟙 U)
  have : IrreducibleSpace T.left := inferInstanceAs (IrreducibleSpace U)
  let hT := etaleMkIdIsTerminal U
  let adj := constantSheafAdj U.smallEtaleTopology AddCommGrpCat.{1} hT
  have unit (M : AddCommGrpCat.{1}) : IsIso (adj.unit.app M) := by
    apply (ConcreteCategory.isIso_iff_bijective _).2
    dsimp only [adj,hT]
    rw [Stacks.ConstantSheaf.constantSheafAdj_unit_app]
    exact Scheme.bijective_toSheafify_const_app_of_irreducibleSpace_addCommGrpCat M T
  have : IsIso adj.unit := NatIso.isIso_of_isIso_app _
  let ff := adj.fullyFaithfulLOfIsIsoUnit
  let := ff.full
  let := ff.faithful
  let res := forget₂ (ModuleCat.{1} R) AddCommGrpCat.{1}
  have : Sheaf.IsConstant U.smallEtaleTopology ((sheafCompose U.smallEtaleTopology res).obj F) :=
    Sheaf.isConstant_of_iso _ e
  let adjR := constantSheafAdj U.smallEtaleTopology (ModuleCat.{1} R) hT
  have : IsIso ((sheafCompose U.smallEtaleTopology res).map (adjR.counit.app F)) := by
    dsimp only [adjR]
    rw [← constantSheafAdj_counit_w]
    infer_instance
  have := isIso_of_reflects_iso (adjR.counit.app F) (sheafCompose U.smallEtaleTopology res)
  let V := F.obj.obj (op T)
  let v : G ≅ res.obj V := asIso (adj.unit.app G) ≪≫
    ((sheafSections U.smallEtaleTopology AddCommGrpCat.{1}).obj (op T)).mapIso e.symm
  let : Finite V := Finite.of_equiv G v.addCommGroupIsoToAddEquiv.toEquiv
  exact ⟨V,Module.Finite.of_finite,⟨(asIso (adjR.counit.app F)).symm⟩⟩

section Rows
variable {X Y U : Scheme.{0}} (f : X ⟶ Y) (u : U ⟶ Y) (q : ℕ)
local notation "Ab" => AddCommGrpCat.{1}
local notation "rows" => (constantSheaf X.smallEtaleTopology (Ab) ⋙
  (etaleAbelianDirectImage.{0,0} f).rightDerived q ⋙ etaleAbelianInverseImage.{0,0} u)
local notation "onOpen" R:arg => (etaleModuleInverseImage.{0,0} R u).obj (properCoefficientRow f R q)

/-- The cohomology sheaf in the proper Leray filtration is the ordinary
higher direct image of the constant free rank-one module. -/
def properRowUnitIso (R : Type) [CommRing R] :
    rightDerivedConstantUnit f q R ≅ properCoefficientRow f R q :=
  ((Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R f).rightDerived q).mapIso
    (etaleModuleTensorUnitIso R X).symm ≪≫
    (Stacks.DerivedIndexing.rightDerivedIso (Stacks.EtaleCohomology.etaleModuleDirectImage.{0,0} R f) q).app (𝟙_ _)

/-- Underlying abelian sheaf on the chosen open of a proper cohomology row. -/
private def restrictedRowForgetIso (R : Type) [CommRing R] :
    (etaleModuleForgetAb.{0,0} R U).obj (onOpen R) ≅ (rows).obj (AddCommGrpCat.of (ULift.{1} R)) := by
  exact ((etaleModuleForgetInverseImageIso.{0,0} R u).app _).symm ≪≫ (etaleAbelianInverseImage.{0,0} u).mapIso
    ((etaleModuleForgetAb.{0,0} R Y).mapIso (properRowUnitIso f q R).symm ≪≫ rightDerivedConstantUnitForgetIso f q R)

variable {k : Type} [Field k] [Fintype k] (ι : Coeff →+* ℂ) (ψ : AddChar k ℂ) (m : ℕ)
local notation "A" => characterOrderLevel ι ψ (m+1)
local notation "Zₘ" => ZMod (2^(m+1))

theorem finiteConstantOrderRow_of_cyclic [IrreducibleSpace U] (V : ModuleCat.{1} (Zₘ)) [Module.Finite (Zₘ) V]
    (v : (onOpen (Zₘ)) ≅ (constantSheaf U.smallEtaleTopology _).obj V) :
    ∃ W : ModuleCat.{1} (A), Module.Finite (A) W ∧ Nonempty ((onOpen (A)) ≅ (constantSheaf U.smallEtaleTopology _).obj W) := by
  classical
  let := characterOrder_dyadicFree ι ψ
  let O := ↥(characterOrder ι ψ)
  let t := Module.Free.ChooseBasisIndex ℤ_[2] O
  let := Fintype.ofFinite t
  let b := Module.Free.chooseBasis ℤ_[2] O
  let B := AddCommGrpCat.of (ULift.{1} (Zₘ))
  let H := (rows)
  let C := constantSheaf U.smallEtaleTopology (Ab)
  let G := (forget₂ (ModuleCat.{1} (Zₘ)) (Ab)).obj V
  let : Finite G := show Finite V from Module.finite_of_finite (Zₘ)
  let z : H.obj B ≅ C.obj G := (restrictedRowForgetIso f u q (Zₘ)).symm ≪≫
    (etaleModuleForgetAb.{0,0} (Zₘ) U).mapIso v ≪≫ (Stacks.ModuleCatLift.constantSheafForget₂Iso.{1} (Zₘ) U.smallEtaleTopology).app V
  let basis : ULift.{1} (A) ≃+ (t → ULift.{1} (Zₘ)) := AddEquiv.ulift.trans
    ((orderLevelCoordinates ι ψ b (m+1)).toAddEquiv.trans
      (AddEquiv.piCongrRight fun _ ↦ (coefficientTowerResidue 2 m).trans AddEquiv.ulift.symm))
  let decomp : AddCommGrpCat.of (ULift.{1} (A)) ≅ ⨁ fun _ : t ↦ B :=
    basis.toAddCommGrpIso ≪≫ (AddCommGrpCat.biproductIsoPi (fun _ : t ↦ B)).symm
  let prod := AddCommGrpCat.of (t → G)
  let : Finite prod := inferInstanceAs (Finite (t → G))
  apply finiteConstantModule_of_underlying (A) _ prod
  exact restrictedRowForgetIso f u q (A) ≪≫ H.mapIso decomp ≪≫ H.mapBiproduct (fun _ : t ↦ B) ≪≫
    biproduct.mapIso (f := fun _ : t ↦ H.obj B) (g := fun _ ↦ C.obj G) (fun _ ↦ z) ≪≫
    (C.mapBiproduct (fun _ : t ↦ G)).symm ≪≫ C.mapIso (AddCommGrpCat.biproductIsoPi (fun _ : t ↦ G))
end Rows
end DimensionGrowth.Katz
